import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.HyperbolicQuaternions

/-! Over every field, hyperbolic quaternion multiplication has tensor rank at least its dimension
four. The algebra is unital, so the products with the identity already give every element, and the
values of the product span the whole algebra; no associativity is used. -/

namespace HyperbolicQuaternions.R007000

open OpenTanuki Catalogue Module

/-- Over every field, hyperbolic quaternion multiplication has tensor rank at least `4`: the
hyperbolic quaternions is unital of dimension four, so every element is the product of the identity
with itself. -/
theorem main (F : Type*) [Field F] :
    4 ≤ bilinearRank (hyperbolicQuaternionMultiplication F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (HyperbolicQuaternions.isUnital F)
  rw [finrank_eq_of_basis (HyperbolicQuaternions.basis F)] at h
  exact h

end HyperbolicQuaternions.R007000
