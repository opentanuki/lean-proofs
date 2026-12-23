import Catalogue.JordanSuperalgebrasVectorType
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of the superalgebras `J(Z, δ)` of vector type against the records
O000241 and M000491, over the fields `ZMod 3` and `ZMod 5` of characteristic `p`: the
multiplication table for `p = 3` in the basis `1, t, t^2, x, t x, t^2 x`, computed outside Lean
from the record's products `f · g = fg`, `f · gx = gx · f = (fg) x`, and
`fx · gx = δ(f) g - f δ(g)` in `F[t]/(t^p)`, the grading and the supercommutativity of the
products for `p = 3`, the identity `1`, and the product of two elements for `p = 5`. -/

namespace Catalogue.Tests.JordanSuperalgebrasVectorType

open Catalogue OpenTanuki Module

/-- `3` is prime, so that `ZMod 3` is a field. -/
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- `5` is prime, so that `ZMod 5` is a field. -/
instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

example : ∀ a b c : Fin 6, JordanSuperalgebrasVectorType.tensor 3 (ZMod 3) a b c =
    (![![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]],
      ![![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0]],
      ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]] :
      Fin 6 → Fin 6 → Fin 6 → ZMod 3) a b c := by
  decide +kernel

/-! The products respect the grading, and they are supercommutative:
`b a = (-1)^(p(a) p(b)) a b` for basis elements `a` and `b`. -/

example : ∀ a b c : Fin 6, JordanSuperalgebrasVectorType.tensor 3 (ZMod 3) a b c ≠ 0 →
    JordanSuperalgebrasVectorType.parity 3 c = JordanSuperalgebrasVectorType.parity 3 a + JordanSuperalgebrasVectorType.parity 3 b := by
  decide +kernel

example : ∀ a b c : Fin 6, JordanSuperalgebrasVectorType.tensor 3 (ZMod 3) a b c =
    (if JordanSuperalgebrasVectorType.parity 3 a = 1 ∧ JordanSuperalgebrasVectorType.parity 3 b = 1 then -1 else 1) * JordanSuperalgebrasVectorType.tensor 3 (ZMod 3) b a c := by
  decide +kernel

example : ∀ b : Fin 6, StructAlg.equivFun ((StructAlg.equivFun.symm (Pi.single 0 1) : JordanSuperalgebrasVectorType 3 (ZMod 3)) *
    StructAlg.equivFun.symm (Pi.single b 1)) = Pi.single b 1 := by
  decide +kernel

example : StructAlg.equivFun (vectorTypeJordanSuperalgebraMultiplication 5 (ZMod 5)
    (![4, 2, 2, 4, 0, 3, 1, 0, 1, 0] : JordanSuperalgebrasVectorType 5 (ZMod 5)) ![2, 3, 1, 3, 4, 0, 4, 1, 0, 1]) =
    ![1, 0, 3, 4, 4, 1, 2, 3, 2, 0] := by
  decide +kernel

end Catalogue.Tests.JordanSuperalgebrasVectorType
