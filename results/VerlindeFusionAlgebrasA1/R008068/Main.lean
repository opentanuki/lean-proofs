import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.VerlindeFusionAlgebrasA1

/-! Over every field `F`, multiplication in the Verlinde fusion algebra `𝒱_k(𝔰𝔩₂)` over `F` has
tensor rank at least `k + 1`. The algebra is unital of dimension `k + 1`, so every element is the
product of the identity with itself, and the values of multiplication span the whole algebra. -/

namespace VerlindeFusionAlgebrasA1.R008068

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Verlinde fusion algebra `𝒱_k(𝔰𝔩₂)` over `F` has
tensor rank at least `k + 1`. -/
theorem main (k : ℕ) (F : Type*) [Field F] :
    k + 1 ≤ bilinearRank (verlindeA1FusionMultiplication k F) := by
  have h := finrank_le_algebraRank_of_isUnital
    (F := F) (Catalogue.VerlindeFusionAlgebrasA1.isUnital k F)
  rw [finrank_eq_of_basis (Catalogue.VerlindeFusionAlgebrasA1.basis k F)] at h
  exact h

end VerlindeFusionAlgebrasA1.R008068
