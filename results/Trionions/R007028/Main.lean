import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.Trionions

/-! Over every field, trionion multiplication has tensor rank at least its dimension three. The
algebra is unital, so the products with the identity already give every element, and the values of
the product span the whole algebra; no associativity is used. -/

namespace Trionions.R007028

open OpenTanuki Catalogue Module

/-- Over every field, trionion multiplication has tensor rank at least `3`: the trionions is unital
of dimension three, so every element is the product of the identity with itself. -/
theorem main (F : Type*) [Field F] :
    3 ≤ bilinearRank (trionionMultiplication F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (Trionions.isUnital F)
  rw [finrank_eq_of_basis (Trionions.basis F)] at h
  exact h

end Trionions.R007028
