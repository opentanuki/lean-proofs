import Catalogue.Properties.Families.CayleyDicksonAlgebras
import Catalogue.Properties.Support.Hypercomplex

/-! The properties of the quaternions `ℍ[R]` that the record O000004 asserts.

* `ℍ[R]` is a ring, so it is unital, associative, and alternative over every commutative ring
  (`isUnital`, `isAssociative`, `isAlternative`).
* The structure tensor of `ℍ[R]` in the basis `1, i, j, k` is that of the Cayley-Dickson algebra
  `A_2`, so `ℍ[R]` is isomorphic to `A_2` (`cayleyDicksonEquiv`), and the properties of `A_2` pass
  to `ℍ[R]`: it is not commutative when `2 ≠ 0` (`not_isCommutative`), commutative when `2 = 0`
  (`isCommutative_of_two_eq_zero`), and a division algebra over every formally real field, such as
  the real numbers (`isDivisionAlgebra`). -/

namespace Catalogue

open OpenTanuki Properties Quaternion

namespace Quaternions

/-- The quaternions over a commutative ring `R` are isomorphic to the Cayley-Dickson algebra `A_2`
over `R`, by the map that sends `e_0, e_1, e_2, e_3` to `1, i, j, k`. -/
noncomputable def cayleyDicksonEquiv (R : Type*) [CommRing R] :
    CayleyDicksonAlgebras 2 R ≃+* Quaternions R :=
  ringEquivOfBasis (Quaternions.basis R) (CayleyDicksonAlgebras.structureTensor_quaternions R)

/-- The quaternions are unital, with identity `1`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (Quaternions R) :=
  ⟨⟨1, fun x => ⟨one_mul x, mul_one x⟩⟩⟩

/-- The quaternions are associative over every commutative ring. -/
theorem isAssociative (R : Type*) [CommRing R] : Properties.IsAssociative (Quaternions R) :=
  isAssociative_iff.2 mul_assoc

/-- The quaternions are alternative over every commutative ring. -/
theorem isAlternative (R : Type*) [CommRing R] : Properties.IsAlternative (Quaternions R) :=
  (isAssociative R).isAlternative

/-- The quaternions are not commutative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isCommutative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsCommutative (Quaternions R) := by
  rw [← isCommutative_congr (cayleyDicksonEquiv R).toMulEquiv]
  exact CayleyDicksonAlgebras.not_isCommutative le_rfl h2

/-- The quaternions are commutative over a commutative ring in which `2 = 0`. -/
theorem isCommutative_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    Properties.IsCommutative (Quaternions R) :=
  (isCommutative_congr (cayleyDicksonEquiv R).toMulEquiv).1
    (CayleyDicksonAlgebras.isCommutative_of_two_eq_zero 2 h2)

/-- The quaternions are a division algebra over every formally real field, such as the real
numbers. -/
theorem isDivisionAlgebra (F : Type*) [Field F] [IsFormallyReal F] :
    Properties.IsDivisionAlgebra (Quaternions F) :=
  (isDivisionAlgebra_congr (cayleyDicksonEquiv F).toMulEquiv).1
    (CayleyDicksonAlgebras.isDivisionAlgebra (by norm_num) F)

end Quaternions

end Catalogue
