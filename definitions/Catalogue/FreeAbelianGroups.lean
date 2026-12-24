import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Int.Defs

/-! O000703 (Free abelian groups). The free abelian group `ℤ^r` of rank `r` is the group of integer
vectors of length `r` under coordinatewise addition. In Lean it is `Fin r → ℤ` written
multiplicatively, so that the free generator `x_i` is `Multiplicative.ofAdd (Pi.single i 1)`. -/

namespace Catalogue

/-- The free abelian group `ℤ^r`: the integer vectors `a : Fin r → ℤ` under addition, written
multiplicatively. -/
abbrev FreeAbelianGroups (r : ℕ) : Type := Multiplicative (Fin r → ℤ)

end Catalogue
