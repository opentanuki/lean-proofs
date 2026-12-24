import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

/-! O000704 (Elementary abelian groups). The elementary abelian group `C_p^n` is the direct product of
`n` cyclic groups of prime order `p`. In Lean it is the additive group of the vectors
`a : Fin n → ZMod p`, written multiplicatively; for `p = 2` it is the group of the group algebras of
record O000009. -/

namespace Catalogue

/-- The elementary abelian group `C_p^n`: the vectors `a : Fin n → ZMod p` under coordinatewise
addition modulo `p`, written multiplicatively. -/
abbrev ElementaryAbelianGroups (p n : ℕ) : Type := Multiplicative (Fin n → ZMod p)

end Catalogue
