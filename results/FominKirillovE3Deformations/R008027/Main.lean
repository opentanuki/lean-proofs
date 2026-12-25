import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.FominKirillovE3Deformations

/-! Over every field `F`, multiplication in the deformation `D_3(α₁, α₂)` of `E_3` over `F` has
tensor rank at least `12`. The algebra is unital of dimension `12`, so every element is the product
of the identity with itself, and the values of multiplication span the whole algebra. -/

namespace FominKirillovE3Deformations.R008027

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the deformation `D_3(α₁, α₂)` of `E_3` over `F` has
tensor rank at least `12`. -/
theorem main (F : Type*) [Field F] (α₁ α₂ : F) :
    12 ≤ bilinearRank (fominKirillovE3DeformationMultiplication F α₁ α₂) := by
  have h := finrank_le_algebraRank_of_isUnital
    (F := F) (Catalogue.FominKirillovE3Deformations.isUnital F α₁ α₂)
  rw [finrank_eq_of_basis (Catalogue.FominKirillovE3Deformations.basis F α₁ α₂)] at h
  exact h

end FominKirillovE3Deformations.R008027
