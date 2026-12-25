import OpenTanuki.Algebra.NaiveBounds
import Catalogue.VerlindeFusionAlgebrasA1

/-! Over every field `F`, multiplication in the Verlinde fusion algebra `𝒱_k(𝔰𝔩₂)` over `F` has
tensor rank at most `(k + 1)²`: one product for each pair of basis elements of the algebra, which
has dimension `k + 1`. -/

namespace VerlindeFusionAlgebrasA1.R008069

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Verlinde fusion algebra `𝒱_k(𝔰𝔩₂)` over `F` has
tensor rank at most `(k + 1)²`. -/
theorem main (k : ℕ) (F : Type*) [Field F] :
    bilinearRank (verlindeA1FusionMultiplication k F) ≤ (k + 1) * (k + 1) := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := VerlindeFusionAlgebrasA1 k F)
  rw [finrank_eq_of_basis (Catalogue.VerlindeFusionAlgebrasA1.basis k F)] at h
  exact h

end VerlindeFusionAlgebrasA1.R008069
