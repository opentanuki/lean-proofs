import Catalogue.Support.Matrices
import Mathlib.LinearAlgebra.Matrix.Block

/-! The two-block upper triangular matrix algebras and their maps: O000103 (Two-block upper
triangular matrix algebras), M000302 (Two-block upper triangular matrix multiplication), M000645
(Two-block upper triangular matrix squaring), and M000646 (Two-block upper triangular matrix
commutator).

The algebra `T_{a,b}(R)` is Mathlib's subalgebra `Matrix.blockTriangularSubalgebra` of `M_{a+b}(R)`
for the blocks `{0, …, a - 1}` and `{a, …, a + b - 1}` (counted from `0`), the matrices whose lower
left `b × a` block vanishes, with its ring and algebra structures. Its basis consists of the matrix
units `E_ij` with `i < a` or `j ≥ a`, ordered by rows; `twoBlockCoord` is the index of `E_ij`, and
`length_twoBlockPositions` counts them, `a² + ab + b²`. -/

namespace Catalogue

open OpenTanuki Module

/-- The positions `(i, j)` of an `(a + b) × (a + b)` matrix with `i < a` or `j ≥ a`, those outside
the lower left `b × a` block. -/
def twoBlockPattern (a b : ℕ) : Fin (a + b) × Fin (a + b) → Bool :=
  fun x => decide ((x.1 : ℕ) < a ∨ a ≤ (x.2 : ℕ))

/-- There are `a² + ab + b²` positions outside the lower left block. -/
theorem length_twoBlockPositions (a b : ℕ) :
    (rowMajorPositions (a + b) (a + b) (twoBlockPattern a b)).length = a ^ 2 + a * b + b ^ 2 := by
  rw [length_rowMajorPositions]
  simpa [twoBlockPattern] using card_twoBlock_pairs a b

/-- The index of the position `(i, j)`, `i < a` or `j ≥ a`, among the positions outside the lower
left block in row-major order. -/
def twoBlockCoord (a b : ℕ) (i j : Fin (a + b)) (h : (i : ℕ) < a ∨ a ≤ (j : ℕ)) :
    Fin (a ^ 2 + a * b + b ^ 2) :=
  Fin.cast (length_twoBlockPositions a b)
    ((positionEquiv (twoBlockPattern a b)).symm ⟨(i, j), by simpa [twoBlockPattern] using h⟩)

/-- The algebra `T_{a,b}(R)` of block upper triangular matrices `((A, B), (0, C))` with an `a × a`
block `A`, an `a × b` block `B`, and a `b × b` block `C` over a commutative ring `R`, the subalgebra
of `M_{a+b}(R)` of the matrices whose lower left `b × a` block vanishes. -/
abbrev TwoBlockUpperTriangularMatrixAlgebras (a b : ℕ) (R : Type*) [CommRing R] : Type _ :=
  ↥(Matrix.blockTriangularSubalgebra R R fun i : Fin (a + b) => decide (a ≤ (i : ℕ)))

private theorem block_lt_iff (a : ℕ) (i j : ℕ) :
    decide (a ≤ j) < decide (a ≤ i) ↔ j < a ∧ a ≤ i := by
  by_cases h1 : a ≤ j <;> by_cases h2 : a ≤ i <;> simp [h1, h2]
  omega

/-- The basis of matrix units `E_ij` of `T_{a,b}(R)` with `i < a` or `j ≥ a`, ordered by rows: the
element with index `twoBlockCoord a b i j h` is `E_ij`. -/
noncomputable def TwoBlockUpperTriangularMatrixAlgebras.basis (a b : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (a ^ 2 + a * b + b ^ 2)) R (TwoBlockUpperTriangularMatrixAlgebras a b R) :=
  (Basis.ofEquivFun (patternEquivFun (R := R) (twoBlockPattern a b)
    (Matrix.blockTriangularSubalgebra R R
      fun i : Fin (a + b) => decide (a ≤ (i : ℕ))).val.toLinearMap
    Subtype.val_injective
    (fun x i j h => x.2 ((block_lt_iff a i j).mpr (by
      simp only [twoBlockPattern, decide_eq_false_iff_not, not_or, not_lt] at h
      omega)))
    (fun y => ⟨patternMatrix _ y, fun i j h => by
      have h' := (block_lt_iff a i j).mp h
      have h'' : ¬((i : ℕ) < a ∨ a ≤ (j : ℕ)) := by omega
      simp [patternMatrix, twoBlockPattern, h'']⟩)
    (fun _ => rfl))).reindex (finCongr (length_twoBlockPositions a b))

namespace TwoBlockUpperTriangularMatrixAlgebras

/-- The coordinate of index `twoBlockCoord a b i j h` of a matrix is its entry `(i, j)`. -/
theorem basis_repr (a b : ℕ) (R : Type*) [CommRing R]
    (x : TwoBlockUpperTriangularMatrixAlgebras a b R)
    (i j : Fin (a + b)) (h : (i : ℕ) < a ∨ a ≤ (j : ℕ)) :
    (basis a b R).repr x (twoBlockCoord a b i j h) = x.1 i j := by
  rw [basis, Basis.repr_reindex_apply, Basis.ofEquivFun_repr_apply]
  exact congrArg (fun q : Fin (a + b) × Fin (a + b) => x.1 q.1 q.2) (get_positionEquiv_symm _ _)

/-- The basis element of index `twoBlockCoord a b i j h` is the matrix unit `E_ij`. -/
theorem basis_apply (a b : ℕ) (R : Type*) [CommRing R] (i j : Fin (a + b))
    (h : (i : ℕ) < a ∨ a ≤ (j : ℕ)) :
    (basis a b R (twoBlockCoord a b i j h) : Matrix (Fin (a + b)) (Fin (a + b)) R) =
      Matrix.single i j 1 := by
  rw [basis, Basis.reindex_apply, Basis.coe_ofEquivFun]
  exact patternMatrix_single (R := R) (twoBlockPattern a b) (i, j)
    (by simpa [twoBlockPattern] using h)

/-- The coordinates of a matrix in the basis are its entries at the positions of the basis elements,
in row-major order. -/
theorem basis_repr_eq (a b : ℕ) (R : Type*) [CommRing R]
    (x : TwoBlockUpperTriangularMatrixAlgebras a b R) :
    ⇑((basis a b R).repr x) =
      patternCoords (twoBlockPattern a b) x.1 ∘ Fin.cast (length_twoBlockPositions a b).symm :=
  rfl

end TwoBlockUpperTriangularMatrixAlgebras

/-- Two-block upper triangular matrix multiplication, the bilinear map `(x, y) ↦ xy` of
`T_{a,b}(R)`: `((A, B), (0, C)) ((A', B'), (0, C')) = ((AA', AB' + BC'), (0, CC'))`. -/
noncomputable def twoBlockUpperTriangularMatrixMultiplication (a b : ℕ) (R : Type*) [CommRing R] :
    TwoBlockUpperTriangularMatrixAlgebras a b R →ₗ[R]
      TwoBlockUpperTriangularMatrixAlgebras a b R →ₗ[R]
      TwoBlockUpperTriangularMatrixAlgebras a b R :=
  LinearMap.mul R (TwoBlockUpperTriangularMatrixAlgebras a b R)

/-- Two-block upper triangular matrix squaring `X ↦ Z := XX`: the coordinates of `Z` in the basis of
matrix units as polynomials in the coordinates of `X`. -/
noncomputable def twoBlockUpperTriangularMatrixSquaring (a b : ℕ) (R : Type*) [CommRing R] :
    Fin (a ^ 2 + a * b + b ^ 2) → MvPolynomial (Fin (a ^ 2 + a * b + b ^ 2)) R :=
  diagonalPolynomial (TwoBlockUpperTriangularMatrixAlgebras.basis a b R)
    (TwoBlockUpperTriangularMatrixAlgebras.basis a b R)
    (LinearMap.mul R (TwoBlockUpperTriangularMatrixAlgebras a b R))

/-- The commutator `[X, Y] := XY - YX` of two block upper triangular matrices. -/
noncomputable def twoBlockUpperTriangularMatrixCommutator (a b : ℕ) (R : Type*) [CommRing R] :
    TwoBlockUpperTriangularMatrixAlgebras a b R →ₗ[R] TwoBlockUpperTriangularMatrixAlgebras a b R
        →ₗ[R]
      TwoBlockUpperTriangularMatrixAlgebras a b R :=
  LinearMap.mk₂ R (fun x y => x * y - y * x)
    (fun x x' y => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun x y y' => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])

end Catalogue
