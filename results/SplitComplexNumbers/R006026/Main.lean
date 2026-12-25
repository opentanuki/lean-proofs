import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.RankHelpers.SplitComplexNumbers
/-! Over every field, multiplication in `F[j]/(j^2 - 1)`, for the split-complex numbers, has tensor
rank at least `2`. The algebra is unital of dimension `2`, so every element is the product of the
identity with itself, and the values of multiplication span the whole algebra. -/

namespace SplitComplexNumbers.R006026

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[j]/(j^2 - 1)` has tensor rank at least `2`. -/
theorem main (F : Type*) [Field F] :
    2 ≤ bilinearRank (splitComplexMultiplication F) := by
  have h := finrank_le_algebraRank F (SplitComplexNumbers F)
  rw [finrank_eq_of_basis (SplitComplexNumbers.basis F)] at h
  exact h

end SplitComplexNumbers.R006026
