import Catalogue.CyclicGroupsOfPrimeOrder
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Defs

/-! Checks of the definition of O000500 (Cyclic groups of prime order) for `p = 5` and `p = 7`,
with values computed by hand from the record's text: residues add modulo `p`, the group has `p`
elements, and the residue `1` has order exactly `p`. -/

namespace Catalogue.Tests.CyclicGroupsOfPrimeOrder

open Catalogue

/-- In `C_5`, the product of the residues `2` and `4` is the residue `1`, since `2 + 4 = 6 ≡ 1`. -/
example : (Multiplicative.ofAdd 2 * Multiplicative.ofAdd 4 : CyclicGroupsOfPrimeOrder 5) =
    Multiplicative.ofAdd 1 := by decide

/-- The identity of `C_5` is the residue `0`. -/
example : (1 : CyclicGroupsOfPrimeOrder 5) = Multiplicative.ofAdd 0 := by decide

/-- The group `C_7` has seven elements. -/
example : Fintype.card (CyclicGroupsOfPrimeOrder 7) = 7 := by decide

/-- The residue `1` of `C_7` has order exactly `7`: its powers with exponents `1, …, 6` differ
from the identity and its seventh power is the identity. -/
example : (∀ k : Fin 7, 0 < k.val →
      (Multiplicative.ofAdd 1 : CyclicGroupsOfPrimeOrder 7) ^ k.val ≠ 1) ∧
    (Multiplicative.ofAdd 1 : CyclicGroupsOfPrimeOrder 7) ^ 7 = 1 := by decide

end Catalogue.Tests.CyclicGroupsOfPrimeOrder
