import OpenTanuki.Algebra.NaiveBounds
import Catalogue.MotorAlgebra

/-! Over every commutative ring `R` with the strong rank condition, multiplication in the motor
algebra `Cl⁺_{3,0,1}(R)` has tensor rank at most `64`: one product for each pair of basis elements
of the algebra, which has dimension `8`. -/

namespace MotorAlgebra.R008036

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in the motor
algebra `Cl⁺_{3,0,1}(R)` has tensor rank at most `64`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (motorAlgebraProduct R) ≤ 8 * 8 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := MotorAlgebra R)
  rw [finrank_eq_of_basis (Catalogue.MotorAlgebra.basis R)] at h
  exact h

end MotorAlgebra.R008036
