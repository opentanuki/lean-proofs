import OpenTanuki.Algebra.NaiveBounds
import Catalogue.FominKirillovE3Deformations

/-! Over every field `F`, multiplication in the deformation `D_3(α₁, α₂)` of `E_3` over `F` has
tensor rank at most `144`: one product for each pair of basis elements of the algebra, which has
dimension `12`. -/

namespace FominKirillovE3Deformations.R008028

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the deformation `D_3(α₁, α₂)` of `E_3` over `F` has
tensor rank at most `144`. -/
theorem main (F : Type*) [Field F] (α₁ α₂ : F) :
    bilinearRank (fominKirillovE3DeformationMultiplication F α₁ α₂) ≤ 12 * 12 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := FominKirillovE3Deformations F α₁ α₂)
  rw [finrank_eq_of_basis (Catalogue.FominKirillovE3Deformations.basis F α₁ α₂)] at h
  exact h

end FominKirillovE3Deformations.R008028
