import Catalogue.Support.Matrices

/-! The strictly upper triangular matrix algebras and their maps: O000102 (Strictly upper triangular
matrix algebras), M000301 (Strictly upper triangular matrix multiplication), M000643 (Strictly upper
triangular matrix squaring), and M000644 (Strictly upper triangular matrix commutator).

The algebra `N_n(R)` is the non-unital subalgebra `strictlyUpperTriangularSubalgebra n R` of
`M_n(R)` of the matrices whose entries on and below the diagonal vanish, with the basis of matrix
units `E_ij`, `i < j`, ordered by rows; `strictCoord n i j h` is the index of `E_ij`. It has no
identity, as the record says, so it has a non-unital ring structure. The record asks for `n ≥ 2`;
the definitions also cover `n = 0` and `n = 1`, where the algebra is zero. -/

namespace Catalogue

open OpenTanuki Module

/-- The strictly upper triangular `n × n` matrices over `R`, a non-unital subalgebra of `M_n(R)`. -/
def strictlyUpperTriangularSubalgebra (n : ℕ) (R : Type*) [CommRing R] :
    NonUnitalSubalgebra R (Matrix (Fin n) (Fin n) R) where
  carrier := {M | ∀ i j, j ≤ i → M i j = 0}
  add_mem' ha hb i j h := by
    rw [Matrix.add_apply, ha i j h, hb i j h, add_zero]
  zero_mem' _ _ _ := rfl
  mul_mem' {M N} hM hN i j h := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ≤ i
    · rw [hM i k hk, zero_mul]
    · rw [hN k j (h.trans (not_le.mp hk).le), mul_zero]
  smul_mem' c M hM i j h := by
    rw [Matrix.smul_apply, hM i j h, smul_zero]

/-- The algebra `N_n(R)` of strictly upper triangular `n × n` matrices over a commutative ring `R`,
with the matrix product. -/
abbrev StrictlyUpperTriangularMatrixAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  ↥(strictlyUpperTriangularSubalgebra n R)

/-- The basis of matrix units `E_ij`, `i < j`, of `N_n(R)`, ordered by rows: the element with index
`strictCoord n i j h` is `E_ij`. -/
noncomputable def StrictlyUpperTriangularMatrixAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (n * (n - 1) / 2)) R (StrictlyUpperTriangularMatrixAlgebras n R) :=
  (Basis.ofEquivFun (patternEquivFun (R := R)
    (fun x : Fin n × Fin n => MatrixShape.skew.IsCoordinate x.1 x.2)
    ({ toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      StrictlyUpperTriangularMatrixAlgebras n R →ₗ[R] Matrix (Fin n) (Fin n) R)
    Subtype.val_injective
    (fun x i j h => (show ∀ i j, j ≤ i → x.1 i j = 0 from x.2) i j
      (by simpa [MatrixShape.IsCoordinate] using h))
    (fun y => ⟨patternMatrix _ y, show ∀ i j, j ≤ i → patternMatrix _ y i j = 0 from
      fun i j h => by
        have h' : ¬((i : ℕ) < j) := not_lt.mpr (Fin.le_def.mp h)
        simp [patternMatrix, MatrixShape.IsCoordinate, h']⟩)
    (fun _ => rfl))).reindex (finCongr (MatrixShape.dim_skew n))

namespace StrictlyUpperTriangularMatrixAlgebras

/-- The coordinate of index `strictCoord n i j h` of a strictly upper triangular matrix is its entry
`(i, j)`. -/
theorem basis_repr (n : ℕ) (R : Type*) [CommRing R] (x : StrictlyUpperTriangularMatrixAlgebras n R)
    (i j : Fin n) (h : i < j) : (basis n R).repr x (strictCoord n i j h) = x.1 i j := by
  rw [basis, Basis.repr_reindex_apply, Basis.ofEquivFun_repr_apply]
  exact congrArg (fun q : Fin n × Fin n => x.1 q.1 q.2) (get_positionEquiv_symm _ _)

/-- The basis element of index `strictCoord n i j h` is the matrix unit `E_ij`. -/
theorem basis_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) (h : i < j) :
    (basis n R (strictCoord n i j h) : Matrix (Fin n) (Fin n) R) = Matrix.single i j 1 := by
  rw [basis, Basis.reindex_apply, Basis.coe_ofEquivFun]
  exact patternMatrix_single (R := R)
    (fun x : Fin n × Fin n => MatrixShape.skew.IsCoordinate x.1 x.2) (i, j)
    (by simpa [MatrixShape.IsCoordinate] using h)

/-- The products of the basis elements are `E_ij E_kl = δ_jk E_il`. -/
theorem basis_mul_basis (n : ℕ) (R : Type*) [CommRing R] (i j k l : Fin n) (h : i < j)
    (h' : k < l) : basis n R (strictCoord n i j h) * basis n R (strictCoord n k l h') =
      if hjk : j = k then basis n R (strictCoord n i l (h.trans (hjk.le.trans_lt h'))) else 0 := by
  apply Subtype.ext
  rw [NonUnitalSubalgebra.coe_mul, basis_apply, basis_apply]
  split_ifs with hjk
  · subst hjk
    rw [basis_apply, Matrix.single_mul_single_same, one_mul]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ hjk]
    rfl

/-- The coordinates of a matrix in the basis are its entries at the positions of the basis elements,
in row-major order. -/
theorem basis_repr_eq (n : ℕ) (R : Type*) [CommRing R]
    (x : StrictlyUpperTriangularMatrixAlgebras n R) :
    ⇑((basis n R).repr x) =
      patternCoords (fun x : Fin n × Fin n => MatrixShape.skew.IsCoordinate x.1 x.2) x.1 ∘
        Fin.cast (MatrixShape.dim_skew n).symm :=
  rfl

end StrictlyUpperTriangularMatrixAlgebras

/-- Strictly upper triangular matrix multiplication, the bilinear map `(x, y) ↦ xy` of `N_n(R)`,
whose product has the entries `z_ik = ∑_{j=i+1}^{k-1} x_ij y_jk`. -/
noncomputable def strictlyUpperTriangularMatrixMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    StrictlyUpperTriangularMatrixAlgebras n R →ₗ[R] StrictlyUpperTriangularMatrixAlgebras n R →ₗ[R]
      StrictlyUpperTriangularMatrixAlgebras n R :=
  LinearMap.mul R (StrictlyUpperTriangularMatrixAlgebras n R)

/-- Strictly upper triangular matrix squaring `X ↦ Z := XX`: the coordinates of `Z` in the basis
`E_ij`, `i < j`, as polynomials in the coordinates of `X`. -/
noncomputable def strictlyUpperTriangularMatrixSquaring (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * (n - 1) / 2) → MvPolynomial (Fin (n * (n - 1) / 2)) R :=
  diagonalPolynomial (StrictlyUpperTriangularMatrixAlgebras.basis n R)
    (StrictlyUpperTriangularMatrixAlgebras.basis n R)
    (LinearMap.mul R (StrictlyUpperTriangularMatrixAlgebras n R))

/-- The commutator `[X, Y] := XY - YX` of two strictly upper triangular `n × n` matrices. -/
noncomputable def strictlyUpperTriangularMatrixCommutator (n : ℕ) (R : Type*) [CommRing R] :
    StrictlyUpperTriangularMatrixAlgebras n R →ₗ[R] StrictlyUpperTriangularMatrixAlgebras n R →ₗ[R]
      StrictlyUpperTriangularMatrixAlgebras n R :=
  LinearMap.mk₂ R (fun x y => x * y - y * x)
    (fun x x' y => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun x y y' => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])

end Catalogue
