import Catalogue.ZinbielAlgebrasZ45
import Catalogue.Properties.Support.Nonassociative

/-! The properties of the Zinbiel algebras `Z⁴₅(α)` that the record O000251 asserts, over every
field and for every `α`.

* `Z⁴₅(α)` is nilpotent (`isNilpotentAlgebra`): with the weights `1, 1, 1, 2` on `e_1, e_2, e_3,
  e_4`, no product of basis elements lowers the weight, so every product of three elements
  vanishes.
* `Z⁴₅(α)` is associative (`isAssociative`), since both `(xy)z` and `x(yz)` vanish. -/

namespace Catalogue.ZinbielAlgebrasZ45

open Properties Nonassoc

/-- For every field `F` and every `α ∈ F`, `Z⁴₅(α)` is nilpotent: every product of three elements
vanishes. -/
theorem isNilpotentAlgebra (F : Type*) [Field F] (α : F) :
    IsNilpotentAlgebra (ZinbielAlgebrasZ45 F α) :=
  StructAlg.isNilpotentAlgebra_of_weight ![1, 1, 1, 2] (fun a => by fin_cases a <;> simp)
    (fun a b c h => by fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [tensor] at h ⊢)
    2 (fun k => by fin_cases k <;> simp)

/-- For every field `F` and every `α ∈ F`, `Z⁴₅(α)` is associative: `(xy)z = 0 = x(yz)`. -/
theorem isAssociative (F : Type*) [Field F] (α : F) : IsAssociative (ZinbielAlgebrasZ45 F α) :=
  isAssociative_iff.2 (mul_assoc F α)

end Catalogue.ZinbielAlgebrasZ45
