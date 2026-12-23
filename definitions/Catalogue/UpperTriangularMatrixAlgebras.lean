import Catalogue.Support.Matrices
import Mathlib.LinearAlgebra.Matrix.Block

/-! The upper triangular matrix algebras and their maps: O000101 (Upper triangular matrix algebras),
M000300 (Upper triangular matrix multiplication), M000640 (Upper triangular matrix squaring),
M000641 (Upper triangular matrix commutator), M000642 (Upper triangular matrix inverse), and M001105
(Triangular solve).

The algebra `T_n(R)` is Mathlib's subalgebra `Matrix.blockTriangularSubalgebra R R id` of `M_n(R)`,
the matrices whose entries below the diagonal vanish, with its ring and algebra structures. Its
basis consists of the matrix units `E_ij`, `i ≤ j`, ordered by rows, and `upperCoord n i j h` is the
index of `E_ij`. The inverse and the triangular solve are rational maps over a field. -/

namespace Catalogue

open OpenTanuki Module

/-- The algebra `T_n(R)` of upper triangular `n × n` matrices over a commutative ring `R`, the
subalgebra of `M_n(R)` of the matrices with zero entries below the diagonal, with the matrix
product. -/
abbrev UpperTriangularMatrixAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  ↥(Matrix.blockTriangularSubalgebra R R (id : Fin n → Fin n))

/-- The basis of matrix units `E_ij`, `i ≤ j`, of `T_n(R)`, ordered by rows: the element with index
`upperCoord n i j h` is `E_ij`. -/
noncomputable def UpperTriangularMatrixAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (n * (n + 1) / 2)) R (UpperTriangularMatrixAlgebras n R) :=
  (Basis.ofEquivFun (patternEquivFun
    (fun x : Fin n × Fin n => MatrixShape.upper.IsCoordinate x.1 x.2)
    (Matrix.blockTriangularSubalgebra R R (id : Fin n → Fin n)).val.toLinearMap
    Subtype.val_injective
    (fun x i j h => x.2 (by simpa [MatrixShape.IsCoordinate] using h))
    (fun y => ⟨patternMatrix _ y, fun i j h => by
      have h' : ¬((i : ℕ) ≤ j) := not_le.mpr (Fin.lt_def.mp h)
      simp [patternMatrix, MatrixShape.IsCoordinate, h']⟩)
    (fun _ => rfl))).reindex (finCongr (MatrixShape.dim_upper n))

namespace UpperTriangularMatrixAlgebras

/-- The coordinate of index `upperCoord n i j h` of an upper triangular matrix is its entry
`(i, j)`. -/
theorem basis_repr (n : ℕ) (R : Type*) [CommRing R] (x : UpperTriangularMatrixAlgebras n R)
    (i j : Fin n) (h : i ≤ j) : (basis n R).repr x (upperCoord n i j h) = x.1 i j := by
  rw [basis, Basis.repr_reindex_apply, Basis.ofEquivFun_repr_apply]
  exact congrArg (fun q : Fin n × Fin n => x.1 q.1 q.2) (get_positionEquiv_symm _ _)

/-- The basis element of index `upperCoord n i j h` is the matrix unit `E_ij`. -/
theorem basis_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) (h : i ≤ j) :
    (basis n R (upperCoord n i j h) : Matrix (Fin n) (Fin n) R) = Matrix.single i j 1 := by
  rw [basis, Basis.reindex_apply, Basis.coe_ofEquivFun]
  exact patternMatrix_single (R := R)
    (fun x : Fin n × Fin n => MatrixShape.upper.IsCoordinate x.1 x.2) (i, j)
    (by simpa [MatrixShape.IsCoordinate] using h)

/-- The products of the basis elements are `E_ij E_kl = δ_jk E_il`. -/
theorem basis_mul_basis (n : ℕ) (R : Type*) [CommRing R] (i j k l : Fin n) (h : i ≤ j)
    (h' : k ≤ l) : basis n R (upperCoord n i j h) * basis n R (upperCoord n k l h') =
      if hjk : j = k then basis n R (upperCoord n i l (h.trans (hjk.le.trans h'))) else 0 := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, basis_apply, basis_apply]
  split_ifs with hjk
  · subst hjk
    rw [basis_apply, Matrix.single_mul_single_same, one_mul]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ hjk]
    rfl

/-- The coordinates of a matrix in the basis are its entries at the positions of the basis elements,
in row-major order. -/
theorem basis_repr_eq (n : ℕ) (R : Type*) [CommRing R] (x : UpperTriangularMatrixAlgebras n R) :
    ⇑((basis n R).repr x) =
      patternCoords (fun x : Fin n × Fin n => MatrixShape.upper.IsCoordinate x.1 x.2) x.1 ∘
        Fin.cast (MatrixShape.dim_upper n).symm :=
  rfl

end UpperTriangularMatrixAlgebras

/-- Upper triangular matrix multiplication, the bilinear map `(x, y) ↦ xy` of `T_n(R)`, whose
product has the entries `z_ik = ∑_{j=i}^{k} x_ij y_jk`. -/
noncomputable def upperTriangularMatrixMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    UpperTriangularMatrixAlgebras n R →ₗ[R] UpperTriangularMatrixAlgebras n R →ₗ[R]
      UpperTriangularMatrixAlgebras n R :=
  LinearMap.mul R (UpperTriangularMatrixAlgebras n R)

/-- Upper triangular matrix squaring `X ↦ Z := XX`: the coordinates of `Z` in the basis `E_ij`,
`i ≤ j`, as polynomials in the coordinates of `X`. -/
noncomputable def upperTriangularMatrixSquaring (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin (n * (n + 1) / 2)) R :=
  diagonalPolynomial (UpperTriangularMatrixAlgebras.basis n R)
    (UpperTriangularMatrixAlgebras.basis n R) (LinearMap.mul R (UpperTriangularMatrixAlgebras n R))

/-- The commutator `[X, Y] := XY - YX` of two upper triangular `n × n` matrices. -/
noncomputable def upperTriangularMatrixCommutator (n : ℕ) (R : Type*) [CommRing R] :
    UpperTriangularMatrixAlgebras n R →ₗ[R] UpperTriangularMatrixAlgebras n R →ₗ[R]
      UpperTriangularMatrixAlgebras n R :=
  LinearMap.mk₂ R (fun x y => x * y - y * x)
    (fun x x' y => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun x y y' => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])

/-- The inverse `X⁻¹ := det(X)⁻¹ adj(X)` of an upper triangular `n × n` matrix `X` over a field `F`:
its entries on and above the diagonal in row-major order as rational functions of the entries of `X`
on and above the diagonal in row-major order. -/
noncomputable def upperTriangularMatrixInverse (n : ℕ) (F : Type*) [Field F] :
    Fin (n * (n + 1) / 2) → StraightLine.Division.RatFun (n * (n + 1) / 2) F :=
  let X := upperOfCoords n (StraightLine.Division.vars (n * (n + 1) / 2) F)
  upperEntries n (X.det⁻¹ • X.adjugate)

/-- The solution `X := U⁻¹B` of `UX = B` for an upper triangular `n × n` matrix `U` and an `n × p`
matrix `B` over a field `F`: the entries of `X` in row-major order as rational functions of
`d + np` variables, `d := n (n + 1) / 2`, of which the first `d` are the entries of `U` on and above
the diagonal in row-major order and the last `np` the entries of `B` in row-major order. -/
noncomputable def triangularSolve (n p : ℕ) (F : Type*) [Field F] :
    Fin (n * p) → StraightLine.Division.RatFun (n * (n + 1) / 2 + n * p) F :=
  let x := StraightLine.Division.vars (n * (n + 1) / 2 + n * p) F
  vecOfMatrix ((upperOfCoords n fun a => x (Fin.castAdd (n * p) a))⁻¹ *
    denseOfCoords n p fun b => x (Fin.natAdd (n * (n + 1) / 2) b))

end Catalogue
