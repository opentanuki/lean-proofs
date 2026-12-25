import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.Pentarnions

/-! Over every field, pentarnion multiplication has tensor rank at least its dimension five. The
algebra is unital, so the products with the identity already give every element, and the values of
the product span the whole algebra; no associativity is used. -/

namespace Pentarnions.R007018

open OpenTanuki Catalogue Module

/-- Over every field, pentarnion multiplication has tensor rank at least `5`: the pentarnions is
unital of dimension five, so every element is the product of the identity with itself. -/
theorem main (F : Type*) [Field F] :
    5 ≤ bilinearRank (pentarnionMultiplication F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (Pentarnions.isUnital F)
  rw [finrank_eq_of_basis (Pentarnions.basis F)] at h
  exact h

end Pentarnions.R007018
