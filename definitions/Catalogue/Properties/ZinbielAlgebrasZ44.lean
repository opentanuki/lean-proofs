import Catalogue.ZinbielAlgebrasZ44
import Catalogue.Properties.Support.Nonassociative

/-! The properties of the Zinbiel algebras `Z⁴₄(α)` that the record O000250 asserts, over every
field and for every `α`.

* `Z⁴₄(α)` is nilpotent (`isNilpotentAlgebra`): with the weights `1, 1, 2, 2` on `e_1, e_2, e_3,
  e_4`, no product of basis elements lowers the weight, so every product of three elements
  vanishes.
* `Z⁴₄(α)` is associative (`isAssociative`), since both `(xy)z` and `x(yz)` vanish. -/

namespace Catalogue.ZinbielAlgebrasZ44

open Properties Nonassoc

/-- For every field `F` and every `α ∈ F`, `Z⁴₄(α)` is nilpotent: every product of three elements
vanishes. -/
theorem isNilpotentAlgebra (F : Type*) [Field F] (α : F) :
    IsNilpotentAlgebra (ZinbielAlgebrasZ44 F α) :=
  StructAlg.isNilpotentAlgebra_of_weight ![1, 1, 2, 2] (fun a => by fin_cases a <;> simp)
    (fun a b c h => by fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [tensor] at h ⊢)
    2 (fun k => by fin_cases k <;> simp)

/-- For every field `F` and every `α ∈ F`, `Z⁴₄(α)` is associative: `(xy)z = 0 = x(yz)`. -/
theorem isAssociative (F : Type*) [Field F] (α : F) : IsAssociative (ZinbielAlgebrasZ44 F α) :=
  isAssociative_iff.2 (mul_assoc F α)

end Catalogue.ZinbielAlgebrasZ44
