import Catalogue.ZinbielAlgebraZ43
import Catalogue.Properties.Support.Nonassociative

/-! The properties of the Zinbiel algebra `Z⁴₃` that the record O000249 asserts.

* `Z⁴₃` is nilpotent over every field (`isNilpotentAlgebra`): with the weights `1, 1, 2, 3` on
  `e_1, e_2, e_3, e_4`, no product of basis elements lowers the weight, so every product of four
  elements vanishes.
* `Z⁴₃` is not associative over every field (`not_isAssociative`), since `(e_1 e_1) e_2 = 0` while
  `e_1 (e_1 e_2) = e_1 e_3 = e_4`. -/

namespace Catalogue.ZinbielAlgebraZ43

open Properties Nonassoc

/-- For every field `F`, `Z⁴₃` is nilpotent: every product of four elements vanishes. -/
theorem isNilpotentAlgebra (F : Type*) [Field F] : IsNilpotentAlgebra (ZinbielAlgebraZ43 F) :=
  StructAlg.isNilpotentAlgebra_of_weight ![1, 1, 2, 3] (fun a => by fin_cases a <;> simp)
    (fun a b c h => by fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [tensor] at h ⊢)
    3 (fun k => by fin_cases k <;> simp)

/-- For every field `F`, `Z⁴₃` is not associative: `(e_1 e_1) e_2 = 0`, while
`e_1 (e_1 e_2) = e_1 e_3 = e_4`. -/
theorem not_isAssociative (F : Type*) [Field F] : ¬IsAssociative (ZinbielAlgebraZ43 F) := by
  refine not_isAssociative_of_tensor 0 0 1 3 ?_
  simp [tensor]

end Catalogue.ZinbielAlgebraZ43
