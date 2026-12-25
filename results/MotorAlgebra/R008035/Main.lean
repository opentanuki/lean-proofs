import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.MotorAlgebra

/-! Over every field `F`, multiplication in the motor algebra `Cl⁺_{3,0,1}(F)` has tensor rank at
least `8`. The algebra is unital of dimension `8`, so every element is the product of the identity
with itself, and the values of multiplication span the whole algebra. -/

namespace MotorAlgebra.R008035

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the motor algebra `Cl⁺_{3,0,1}(F)` has tensor rank at
least `8`. -/
theorem main (F : Type*) [Field F] :
    8 ≤ bilinearRank (motorAlgebraProduct F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (Catalogue.MotorAlgebra.isUnital F)
  rw [finrank_eq_of_basis (Catalogue.MotorAlgebra.basis F)] at h
  exact h

end MotorAlgebra.R008035
