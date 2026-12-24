import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.TypeTags.Basic

/-! O000500 (Cyclic groups of prime order). The cyclic group `C_p` of prime order `p` is the set
`{0, 1, …, p - 1}` of residues modulo `p` with addition modulo `p`, written multiplicatively, so
that the residue `1` generates it. In Lean it is `Multiplicative (ZMod p)`. -/

namespace Catalogue

/-- The cyclic group `C_p`: the residues `0, 1, …, p - 1` modulo `p` with addition modulo `p`,
written multiplicatively. The record's parameter `p` is a prime; the type is defined for every
natural number `p`. -/
abbrev CyclicGroupsOfPrimeOrder (p : ℕ) : Type := Multiplicative (ZMod p)

end Catalogue
