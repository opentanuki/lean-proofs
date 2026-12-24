import Catalogue.BrandtSemigroupAlgebras
import Mathlib.Data.ZMod.Defs

/-! Checks of the definitions of the Brandt semigroups and their algebras against the records
O000644 and O000645, with values computed outside Lean from the product
`(i, g, j)(k, h, l) = (i, gh, l)` if `j = k` and `0` otherwise: products in `B(ℤ/2, 3)` and
positions in its listing. -/

namespace Catalogue.Tests.BrandtSemigroupAlgebras

open Catalogue BrandtSemigroups

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev G := Multiplicative (ZMod 2)

/-- The element `ofAdd a` of `G`. -/
abbrev g (a : ZMod 2) : G := Multiplicative.ofAdd a

/-- The enumeration of `G` by `0, 1`. -/
def e : G ≃ Fin 2 := Multiplicative.toAdd

/-- Three products in `B(ℤ/2, 3)`. -/
example : (elem 0 (g 1) 2 * elem 2 (g 1) 1 : BrandtSemigroups G 3) = elem 0 (g 0) 1 ∧
    (elem 0 (g 1) 2 * elem 1 (g 0) 0 : BrandtSemigroups G 3) = zero ∧
    (elem 2 (g 0) 0 * elem 0 (g 1) 2 : BrandtSemigroups G 3) = elem 2 (g 1) 2 := by
  decide

/-- In the listing of `B(ℤ/2, 3)`, `(2, 1, 0)` is at position `15` and the zero at `18`. -/
example : (BrandtSemigroupAlgebras.equivFin (n := 3) e (elem 2 (g 1) 0) : ℕ) = 15 ∧
    (BrandtSemigroupAlgebras.equivFin (n := 3) e zero : ℕ) = 18 := by
  decide

/-- `B(ℤ/2, 3)` has `3² · 2 + 1 = 19` elements. -/
example : Fintype.card (BrandtSemigroups G 3) = 19 := by
  decide

end Catalogue.Tests.BrandtSemigroupAlgebras
