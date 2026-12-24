import Catalogue.TwoBlockUpperTriangularMatrixAlgebras
import Catalogue.Properties.Support.MatricesSemigroups

/-! The properties of the two-block upper triangular matrix algebras `T_{a,b}(R)` that the record
O000103 asserts. The rows and columns are numbered from `0`, so the first block has the indices
`0, …, a - 1` and the matrix unit `E_{1,a+1}` of the record is `Matrix.single 0 a 1`.

* `T_{a,b}(R)` is unital and associative over every commutative ring (`isUnital`,
  `isAssociative`), being a subalgebra of `M_{a+b}(R)`.
* For `a, b ≥ 1`, `T_{a,b}(R)` is not commutative over a nontrivial commutative ring, since
  `E_11 E_{1,a+1} = E_{1,a+1}` and `E_{1,a+1} E_11 = 0` (`not_isCommutative`), not semisimple over
  a field, since `N := E_{1,a+1}` satisfies `NXN = 0` for every `X` in the algebra
  (`not_isSemisimple`), and not local over a nontrivial commutative ring, since `E_11` is an
  idempotent other than `0` and `1` (`not_isLocal`). -/

namespace Catalogue

open OpenTanuki Properties

namespace TwoBlockUpperTriangularMatrixAlgebras

/-- The matrix unit `E_ij` with `i < a` or `j ≥ a`, numbered from `0`, as an element of
`T_{a,b}(R)`. -/
def unit {a b : ℕ} (R : Type*) [CommRing R] (i j : Fin (a + b)) (h : (i : ℕ) < a ∨ a ≤ (j : ℕ)) :
    TwoBlockUpperTriangularMatrixAlgebras a b R :=
  ⟨Matrix.single i j 1, Matrix.blockTriangular_single (by
    rcases h with h | h
    · simp [Nat.not_le.2 h]
    · simp [h]) 1⟩

/-- The underlying matrix of `unit R i j h` is `E_ij`. -/
@[simp] theorem coe_unit {a b : ℕ} (R : Type*) [CommRing R] (i j : Fin (a + b))
    (h : (i : ℕ) < a ∨ a ≤ (j : ℕ)) :
    (unit R i j h : Matrix (Fin (a + b)) (Fin (a + b)) R) = Matrix.single i j 1 :=
  rfl

/-- `T_{a,b}(R)` is unital, with the identity matrix as its identity. -/
theorem isUnital (a b : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (TwoBlockUpperTriangularMatrixAlgebras a b R) :=
  isUnital_of_mulOneClass _

/-- `T_{a,b}(R)` is associative. -/
theorem isAssociative (a b : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (TwoBlockUpperTriangularMatrixAlgebras a b R) :=
  isAssociative_of_semigroup _

/-- `T_{a,b}(R)` is not commutative for `a, b ≥ 1` over every nontrivial commutative ring: the
matrix units satisfy `E_11 E_{1,a+1} = E_{1,a+1}` and `E_{1,a+1} E_11 = 0`. -/
theorem not_isCommutative {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (R : Type*) [CommRing R]
    [Nontrivial R] : ¬IsCommutative (TwoBlockUpperTriangularMatrixAlgebras a b R) := by
  intro h
  have h1 := congrArg Subtype.val (isCommutative_iff.1 h
    (unit R ⟨0, by omega⟩ ⟨0, by omega⟩ (Or.inl ha))
    (unit R ⟨0, by omega⟩ ⟨a, by omega⟩ (Or.inr le_rfl)))
  simp only [Subalgebra.coe_mul, coe_unit] at h1
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _
    (by simp [Fin.ext_iff]; omega), one_mul] at h1
  exact Matrix.single_one_ne_zero _ _ h1

/-- `T_{a,b}(F)` is not semisimple for `a, b ≥ 1` over every field `F`: the matrix unit
`N := E_{1,a+1}` is not zero and `NXN = x_{a+1,1} N = 0` for every `X` in the algebra, whose lower
left block vanishes. -/
theorem not_isSemisimple {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (F : Type*) [Field F] :
    ¬IsSemisimple (TwoBlockUpperTriangularMatrixAlgebras a b F) := by
  refine not_isSemisimple_of_mul_mul_eq_zero (unit F ⟨0, by omega⟩ ⟨a, by omega⟩ (Or.inr le_rfl))
    (fun h => Matrix.single_one_ne_zero (R := F) _ _ (congrArg Subtype.val h)) fun X =>
      Subtype.ext ?_
  simp only [Subalgebra.coe_mul, coe_unit, Matrix.single_mul_mul_single, ZeroMemClass.coe_zero]
  rw [X.2 (i := ⟨a, by omega⟩) (j := ⟨0, by omega⟩) (by simp [Nat.not_le.2 ha]), mul_zero,
    zero_mul, Matrix.single_zero]

/-- `T_{a,b}(R)` is not local for `a, b ≥ 1` over every nontrivial commutative ring, since the
matrix unit `E_11` is an idempotent other than `0` and `1`. -/
theorem not_isLocal {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsLocal (TwoBlockUpperTriangularMatrixAlgebras a b R) :=
  not_isLocal_of_isIdempotentElem (unit R ⟨0, by omega⟩ ⟨0, by omega⟩ (Or.inl ha))
    (Subtype.ext (Matrix.single_mul_single_self _))
    (fun h => Matrix.single_one_ne_zero (R := R) _ _ (congrArg Subtype.val h))
    (fun h => Matrix.single_self_ne_one (R := R) (j := ⟨a, by omega⟩) (by simp [Fin.ext_iff]; omega)
      (congrArg Subtype.val h))

end TwoBlockUpperTriangularMatrixAlgebras

end Catalogue
