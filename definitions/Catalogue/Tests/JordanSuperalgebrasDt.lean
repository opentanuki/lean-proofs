import Catalogue.JordanSuperalgebrasDt

/-! Checks of the definitions of the superalgebras `D_t` against the records O000236 and M000486
for `t = 5` over `ℚ`: the multiplication table in the basis `e_1, e_2, z, w` computed outside Lean
from the products listed in the record, the grading and the supercommutativity of the products,
the identity `e_1 + e_2` that the record states, and the product of `x := (1, 2, -3, 1/2)` and
`y := (2, -1, 1/2, 3)`. -/

namespace Catalogue.Tests.JordanSuperalgebrasDt

open Catalogue OpenTanuki Module

/-- `2` is invertible in `ℚ`. -/
instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

example : ∀ a b c : Fin 4, JordanSuperalgebrasDt.tensor ℚ 5 a b c =
    (![![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1/2, 0], ![0, 0, 0, 1/2]],
      ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1/2, 0], ![0, 0, 0, 1/2]],
      ![![0, 0, 1/2, 0], ![0, 0, 1/2, 0], ![0, 0, 0, 0], ![1, 5, 0, 0]],
      ![![0, 0, 0, 1/2], ![0, 0, 0, 1/2], ![-1, -5, 0, 0], ![0, 0, 0, 0]]] :
      Fin 4 → Fin 4 → Fin 4 → ℚ) a b c := by
  decide +kernel

/-! The products respect the grading, and they are supercommutative:
`b a = (-1)^(p(a) p(b)) a b` for basis elements `a` and `b`. -/

example : ∀ a b c : Fin 4, JordanSuperalgebrasDt.tensor ℚ 5 a b c ≠ 0 →
    JordanSuperalgebrasDt.parity c = JordanSuperalgebrasDt.parity a + JordanSuperalgebrasDt.parity b := by
  decide +kernel

example : ∀ a b c : Fin 4, JordanSuperalgebrasDt.tensor ℚ 5 a b c =
    (if JordanSuperalgebrasDt.parity a = 1 ∧ JordanSuperalgebrasDt.parity b = 1 then -1 else 1) * JordanSuperalgebrasDt.tensor ℚ 5 b a c := by
  decide +kernel

example : ∀ b : Fin 4, StructAlg.equivFun ((StructAlg.equivFun.symm ![1, 1, 0, 0] : JordanSuperalgebrasDt ℚ 5) *
    (StructAlg.equivFun.symm (Pi.single b 1) : JordanSuperalgebrasDt ℚ 5)) = Pi.single b 1 ∧ StructAlg.equivFun ((StructAlg.equivFun.symm (Pi.single b 1) : JordanSuperalgebrasDt ℚ 5) *
    (StructAlg.equivFun.symm ![1, 1, 0, 0] : JordanSuperalgebrasDt ℚ 5)) = Pi.single b 1 := by
  decide +kernel

example : StructAlg.equivFun (jordanSuperalgebraDtMultiplication ℚ 5
    (![1, 2, -3, 1/2] : JordanSuperalgebrasDt ℚ 5) ![2, -1, 1/2, 3]) = ![-29/4, -193/4, -3/4, 19/4] := by
  decide +kernel

end Catalogue.Tests.JordanSuperalgebrasDt
