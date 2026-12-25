import OpenTanuki.Algebra.NaiveBounds
import Catalogue.FaceSemigroupAlgebrasLineArrangements

/-! Over every field `F`, multiplication in the face semigroup algebra `F[𝓕_c]` of an arrangement of
`c ≥ 2` lines has tensor rank at most `(4 c + 1)²`: one product for each pair of basis elements of
the algebra, which has dimension `4 c + 1`. -/

namespace FaceSemigroupAlgebrasLineArrangements.R008084

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the face semigroup algebra `F[𝓕_c]` of an arrangement of
`c ≥ 2` lines has tensor rank at most `(4 c + 1)²`. -/
theorem main (c : ℕ) (hc : 2 ≤ c) (F : Type*) [Field F] :
    bilinearRank (lineArrangementFaceMultiplication c hc F) ≤ (4 * c + 1) * (4 * c + 1) := by
  have h := algebraRank_le_finrank_mul_finrank
    (R := F) (A := FaceSemigroupAlgebrasLineArrangements c hc F)
  rw [finrank_eq_of_basis (Catalogue.FaceSemigroupAlgebrasLineArrangements.basis c hc F)] at h
  rw [← Catalogue.FaceSemigroupAlgebrasLineArrangements.length_faces c]
  exact h

end FaceSemigroupAlgebrasLineArrangements.R008084
