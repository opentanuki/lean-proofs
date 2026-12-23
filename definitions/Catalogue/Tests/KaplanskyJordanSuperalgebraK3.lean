import Catalogue.KaplanskyJordanSuperalgebraK3

/-! Checks of the definitions of the Kaplansky superalgebra `K_3` against the records O000235 and
M000485 over `ℚ`: the multiplication table in the basis `e, z, w` computed outside Lean from the
products listed in the record, the grading and the supercommutativity of the products, and the
product of `x := (1, 2, -3)` and `y := (2, -1, 1/2)`. -/

namespace Catalogue.Tests.KaplanskyJordanSuperalgebraK3

open Catalogue OpenTanuki Module

/-- `2` is invertible in `ℚ`. -/
instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

example : ∀ a b c : Fin 3, KaplanskyJordanSuperalgebraK3.tensor ℚ a b c =
    (![![![1, 0, 0], ![0, 1/2, 0], ![0, 0, 1/2]],
      ![![0, 1/2, 0], ![0, 0, 0], ![1, 0, 0]],
      ![![0, 0, 1/2], ![-1, 0, 0], ![0, 0, 0]]] :
      Fin 3 → Fin 3 → Fin 3 → ℚ) a b c := by
  decide +kernel

/-! The products respect the grading, and they are supercommutative:
`b a = (-1)^(p(a) p(b)) a b` for basis elements `a` and `b`. -/

example : ∀ a b c : Fin 3, KaplanskyJordanSuperalgebraK3.tensor ℚ a b c ≠ 0 →
    KaplanskyJordanSuperalgebraK3.parity c = KaplanskyJordanSuperalgebraK3.parity a + KaplanskyJordanSuperalgebraK3.parity b := by
  decide +kernel

example : ∀ a b c : Fin 3, KaplanskyJordanSuperalgebraK3.tensor ℚ a b c =
    (if KaplanskyJordanSuperalgebraK3.parity a = 1 ∧ KaplanskyJordanSuperalgebraK3.parity b = 1 then -1 else 1) * KaplanskyJordanSuperalgebraK3.tensor ℚ b a c := by
  decide +kernel

example : StructAlg.equivFun (kaplanskySuperalgebraMultiplication ℚ
    (![1, 2, -3] : KaplanskyJordanSuperalgebraK3 ℚ) ![2, -1, 1/2]) = ![0, 3/2, -11/4] := by
  decide +kernel

end Catalogue.Tests.KaplanskyJordanSuperalgebraK3
