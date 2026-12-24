import Catalogue.ZinbielAlgebraZ42
import Catalogue.Properties.Support.Nonassociative

/-! The properties of the Zinbiel algebra `Z⁴₂` that the record O000248 asserts.

* `Z⁴₂` is nilpotent over every field (`isNilpotentAlgebra`): with the weights `1, 1, 2, 3` on
  `e_1, e_2, e_3, e_4`, no product of basis elements lowers the weight, so every product of four
  elements vanishes.
* `Z⁴₂` is not associative over every field (`not_isAssociative`), since `(e_1 e_1) e_1 = 2 e_4`
  while `e_1 (e_1 e_1) = e_4`. -/

namespace Catalogue.ZinbielAlgebraZ42

open Properties Nonassoc

/-- For every field `F`, `Z⁴₂` is nilpotent: every product of four elements vanishes. -/
theorem isNilpotentAlgebra (F : Type*) [Field F] : IsNilpotentAlgebra (ZinbielAlgebraZ42 F) :=
  StructAlg.isNilpotentAlgebra_of_weight ![1, 1, 2, 3] (fun a => by fin_cases a <;> simp)
    (fun a b c h => by fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [tensor] at h ⊢)
    3 (fun k => by fin_cases k <;> simp)

/-- For every field `F`, `Z⁴₂` is not associative: `(e_1 e_1) e_1 = 2 e_4`, while
`e_1 (e_1 e_1) = e_4`. -/
theorem not_isAssociative (F : Type*) [Field F] : ¬IsAssociative (ZinbielAlgebraZ42 F) := by
  refine not_isAssociative_of_tensor 0 0 0 3 fun h => one_ne_zero (α := F) ?_
  simp [tensor] at h
  linear_combination h

end Catalogue.ZinbielAlgebraZ42
