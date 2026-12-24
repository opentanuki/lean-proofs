import Catalogue.UpperTriangularMatrixAlgebras
import Catalogue.Properties.Support.MatricesSemigroups

/-! The properties of the upper triangular matrix algebras `T_n(R)` that the record O000101
asserts.

* `T_n(R)` is unital and associative over every commutative ring (`isUnital`, `isAssociative`),
  being a subalgebra of `M_n(R)`.
* `T_n(R)` is commutative for `n ≤ 1` (`isCommutative`), as a subalgebra of the commutative
  `M_n(R)`, and not commutative for `n ≥ 2` over every nontrivial commutative ring, since
  `E_11 E_12 = E_12` and `E_12 E_11 = 0` (`not_isCommutative`).
* Over a field, `T_n(F)` is not semisimple for `n ≥ 2` (`not_isSemisimple`): the matrix unit
  `N := E_1n` satisfies `NXN = x_n1 N = 0` for every upper triangular `X`.
* Over every nontrivial commutative ring, `T_n(R)` is not local for `n ≥ 2`, since `E_11` is an
  idempotent other than `0` and `1` (`not_isLocal`). -/

namespace Catalogue

open OpenTanuki Properties

namespace UpperTriangularMatrixAlgebras

/-- The matrix unit `E_ij` with `i ≤ j` as an element of `T_n(R)`. -/
def unit {n : ℕ} (R : Type*) [CommRing R] (i j : Fin n) (h : i ≤ j) :
    UpperTriangularMatrixAlgebras n R :=
  ⟨Matrix.single i j 1, Matrix.blockTriangular_single h 1⟩

/-- The underlying matrix of `unit R i j h` is `E_ij`. -/
@[simp] theorem coe_unit {n : ℕ} (R : Type*) [CommRing R] (i j : Fin n) (h : i ≤ j) :
    (unit R i j h : Matrix (Fin n) (Fin n) R) = Matrix.single i j 1 :=
  rfl

/-- `T_n(R)` is unital, with the identity matrix as its identity. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (UpperTriangularMatrixAlgebras n R) :=
  isUnital_of_mulOneClass _

/-- `T_n(R)` is associative. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (UpperTriangularMatrixAlgebras n R) :=
  isAssociative_of_semigroup _

/-- `T_n(R)` is commutative for `n ≤ 1`, as a subalgebra of the commutative algebra `M_n(R)`. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (R : Type*) [CommRing R] :
    IsCommutative (UpperTriangularMatrixAlgebras n R) := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  exact (Matrix.isCommutative_of_subsingleton (R := R)).of_injective Subtype.val_injective
    fun _ _ => rfl

/-- `T_n(R)` is not commutative for `n ≥ 2` over every nontrivial commutative ring: the matrix
units satisfy `E_11 E_12 = E_12` and `E_12 E_11 = 0`. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsCommutative (UpperTriangularMatrixAlgebras n R) := by
  intro h
  have h1 := congrArg Subtype.val (isCommutative_iff.1 h
    (unit R ⟨0, by omega⟩ ⟨0, by omega⟩ le_rfl)
    (unit R ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.le_def])))
  simp only [Subalgebra.coe_mul, coe_unit] at h1
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _
    (by simp [Fin.ext_iff]), one_mul] at h1
  exact Matrix.single_one_ne_zero _ _ h1

/-- `T_n(F)` is not semisimple for `n ≥ 2` over every field `F`: the matrix unit `N := E_1n` is not
zero and `NXN = x_n1 N = 0` for every upper triangular matrix `X`. -/
theorem not_isSemisimple {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    ¬IsSemisimple (UpperTriangularMatrixAlgebras n F) := by
  refine not_isSemisimple_of_mul_mul_eq_zero (unit F ⟨0, by omega⟩ ⟨n - 1, by omega⟩
    (by simp [Fin.le_def])) (fun h => Matrix.single_one_ne_zero (R := F) _ _
      (congrArg Subtype.val h)) fun X => Subtype.ext ?_
  simp only [Subalgebra.coe_mul, coe_unit, Matrix.single_mul_mul_single, ZeroMemClass.coe_zero]
  rw [X.2 (show (id ⟨0, by omega⟩ : Fin n) < id ⟨n - 1, by omega⟩ by simp [Fin.lt_def]; omega),
    mul_zero, zero_mul, Matrix.single_zero]

/-- `T_n(R)` is not local for `n ≥ 2` over every nontrivial commutative ring, since the matrix unit
`E_11` is an idempotent other than `0` and `1`. -/
theorem not_isLocal {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsLocal (UpperTriangularMatrixAlgebras n R) :=
  not_isLocal_of_isIdempotentElem (unit R ⟨0, by omega⟩ ⟨0, by omega⟩ le_rfl)
    (Subtype.ext (Matrix.single_mul_single_self _))
    (fun h => Matrix.single_one_ne_zero (R := R) _ _ (congrArg Subtype.val h))
    (fun h => Matrix.single_self_ne_one (R := R) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
      (congrArg Subtype.val h))

end UpperTriangularMatrixAlgebras

end Catalogue
