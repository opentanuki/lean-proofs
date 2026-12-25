import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.SplitQuaternions

/-! Over every field `F`, multiplication in the split quaternions `ℍˢ_F` has tensor rank at least
`4`. The algebra is unital of dimension `4`, so every element is the product of the identity with
itself, and the values of multiplication span the whole algebra. -/

namespace SplitQuaternions.R008052

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the split quaternions `ℍˢ_F` has tensor rank at least
`4`. -/
theorem main (F : Type*) [Field F] :
    4 ≤ bilinearRank (splitQuaternionMultiplication F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (Catalogue.SplitQuaternions.isUnital F)
  rw [finrank_eq_of_basis (Catalogue.SplitQuaternions.basis F)] at h
  exact h

end SplitQuaternions.R008052
