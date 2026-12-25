import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.FaceSemigroupAlgebrasLineArrangements

/-! Over every field `F`, multiplication in the face semigroup algebra `F[𝓕_c]` of an arrangement of
`c ≥ 2` lines has tensor rank at least `4 * c + 1`. The algebra is unital of dimension `4 c + 1`, so
every element is the product of the identity with itself, and the values of multiplication span the
whole algebra. -/

namespace FaceSemigroupAlgebrasLineArrangements.R008083

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the face semigroup algebra `F[𝓕_c]` of an arrangement of
`c ≥ 2` lines has tensor rank at least `4 * c + 1`. -/
theorem main (c : ℕ) (hc : 2 ≤ c) (F : Type*) [Field F] :
    4 * c + 1 ≤ bilinearRank (lineArrangementFaceMultiplication c hc F) := by
  have h := finrank_le_algebraRank_of_isUnital
    (F := F) (Catalogue.FaceSemigroupAlgebrasLineArrangements.isUnital c hc F)
  rw [finrank_eq_of_basis (Catalogue.FaceSemigroupAlgebrasLineArrangements.basis c hc F)] at h
  rw [← Catalogue.FaceSemigroupAlgebrasLineArrangements.length_faces c]
  exact h

end FaceSemigroupAlgebrasLineArrangements.R008083
