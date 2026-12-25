import Catalogue.RankHelpers.ResidueFieldTransfer
import Catalogue.Integers

/-! Over the integers, integer multiplication `(a, b) ↦ a b`, a bilinear map of rank one
modules, has tensor rank at least `1`. The ring is unital with the basis `1`; the integers do not
form a field, so the bound comes from reducing the coefficients to a residue field, where the
product of the identity with itself is not zero. -/

namespace Integers.R009042

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over the integers, integer multiplication has tensor rank at least `1`. -/
theorem main : 1 ≤ bilinearRank integerMultiplication := by
  exact le_algebraRank_of_left_unit Integers.basis 1 one_mul

end Integers.R009042
