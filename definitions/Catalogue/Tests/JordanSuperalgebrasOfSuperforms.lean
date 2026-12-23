import Catalogue.JordanSuperalgebrasOfSuperforms

/-! Checks of the definitions of the superalgebras `J(V, f)` against the records O000238 and
M000488 over `ℚ`: the multiplication tables for `(m, n) = (2, 1)` and `(1, 2)`, in the bases
`e, v_1, v_2, y_1, y_2` and `e, v_1, y_1, y_2, y_3, y_4`, computed outside Lean from the record's
product `(α e + v)(β e + w) = (αβ + f(v, w)) e + α w + β v`, the grading and the supercommutativity
of the products for `(m, n) = (2, 1)`, and the product of two elements. -/

namespace Catalogue.Tests.JordanSuperalgebrasOfSuperforms

open Catalogue OpenTanuki Module

example : ∀ a b c : Fin 5, JordanSuperalgebrasOfSuperforms.tensor 2 1 ℚ a b c =
    (![![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]],
      ![![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
      ![![0, 0, 1, 0, 0], ![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
      ![![0, 0, 0, 1, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]] :
      Fin 5 → Fin 5 → Fin 5 → ℚ) a b c := by
  decide +kernel

example : ∀ a b c : Fin 6, JordanSuperalgebrasOfSuperforms.tensor 1 2 ℚ a b c =
    (![![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]],
      ![![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
      ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]] :
      Fin 6 → Fin 6 → Fin 6 → ℚ) a b c := by
  decide +kernel

/-! The products respect the grading, and they are supercommutative:
`b a = (-1)^(p(a) p(b)) a b` for basis elements `a` and `b`. -/

example : ∀ a b c : Fin 5, JordanSuperalgebrasOfSuperforms.tensor 2 1 ℚ a b c ≠ 0 →
    JordanSuperalgebrasOfSuperforms.parity 2 1 c = JordanSuperalgebrasOfSuperforms.parity 2 1 a + JordanSuperalgebrasOfSuperforms.parity 2 1 b := by
  decide +kernel

example : ∀ a b c : Fin 5, JordanSuperalgebrasOfSuperforms.tensor 2 1 ℚ a b c =
    (if JordanSuperalgebrasOfSuperforms.parity 2 1 a = 1 ∧ JordanSuperalgebrasOfSuperforms.parity 2 1 b = 1 then -1 else 1) * JordanSuperalgebrasOfSuperforms.tensor 2 1 ℚ b a c := by
  decide +kernel

example : StructAlg.equivFun (superformJordanSuperalgebraMultiplication 2 1 ℚ
    (![1, 2, -3, 1/2, 2] : JordanSuperalgebrasOfSuperforms 2 1 ℚ) ![2, -1, 1/2, 3, -1]) =
    ![-8, 3, -11/2, 4, 3] := by
  decide +kernel

end Catalogue.Tests.JordanSuperalgebrasOfSuperforms
