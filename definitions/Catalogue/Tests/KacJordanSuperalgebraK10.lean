import Catalogue.KacJordanSuperalgebraK10

/-! Checks of the definitions of the Kac superalgebra `K_10` against the records O000237 and
M000487 over `ℚ`: the multiplication table in the basis `e_1, uz, uw, vz, vw, e_2, z, w, u, v`
computed outside Lean from the products listed in the record and the stated symmetries, the
grading and the supercommutativity of the products, the identity `e_1 + e_2` that the record
states, and the product of two elements. -/

namespace Catalogue.Tests.KacJordanSuperalgebraK10

open Catalogue OpenTanuki Module

/-- `2` is invertible in `ℚ`. -/
instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

example : ∀ a b c : Fin 10, KacJordanSuperalgebraK10.tensor ℚ a b c =
    (![![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2]],
      ![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0]],
      ![![0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0]],
      ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2]],
      ![![0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, -3, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0], ![-1, 0, 0, 0, 0, 3, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, -3, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 3, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]] :
      Fin 10 → Fin 10 → Fin 10 → ℚ) a b c := by
  decide +kernel

/-! The products respect the grading, and they are supercommutative:
`b a = (-1)^(p(a) p(b)) a b` for basis elements `a` and `b`. -/

example : ∀ a b c : Fin 10, KacJordanSuperalgebraK10.tensor ℚ a b c ≠ 0 →
    KacJordanSuperalgebraK10.parity c = KacJordanSuperalgebraK10.parity a + KacJordanSuperalgebraK10.parity b := by
  decide +kernel

example : ∀ a b c : Fin 10, KacJordanSuperalgebraK10.tensor ℚ a b c =
    (if KacJordanSuperalgebraK10.parity a = 1 ∧ KacJordanSuperalgebraK10.parity b = 1 then -1 else 1) * KacJordanSuperalgebraK10.tensor ℚ b a c := by
  decide +kernel

example : ∀ b : Fin 10, StructAlg.equivFun ((StructAlg.equivFun.symm ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0] : KacJordanSuperalgebraK10 ℚ) *
    (StructAlg.equivFun.symm (Pi.single b 1) : KacJordanSuperalgebraK10 ℚ)) = Pi.single b 1 := by
  decide +kernel

example : StructAlg.equivFun (kacSuperalgebraMultiplication ℚ
    (![-2, 1, 1, -2, -1, 1, 0, 2, 1, -3] : KacJordanSuperalgebraK10 ℚ) ![1, -3, 3, 0, -1, 1, -2, -2, 2, 0]) =
    ![24, 5, -11, 4, 7, -29, 14, -3, 6, -5] := by
  decide +kernel

end Catalogue.Tests.KacJordanSuperalgebraK10
