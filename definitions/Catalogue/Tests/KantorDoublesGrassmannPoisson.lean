import Catalogue.KantorDoublesGrassmannPoisson

/-! Checks of the definitions of the Kantor doubles `J(Γ_n)` against the records O000240 and
M000490 over `ℚ`. The expected values were computed outside Lean from the record's products
`a • b = ab`, `a • b̄ = (ab)‾`, `ā • b = (-1)^p(b) (ab)‾`, and `ā • b̄ = (-1)^p(b) {a, b}`, with
the Grassmann product of monomials and the bracket `{f, g} = (-1)^p(f) ∑ j, ∂_j f ∂_j g`: the
multiplication table for `n = 2` in the basis `1, e_1, e_2, e_1 e_2, 1̄, ē_1, ē_2, (e_1 e_2)‾`, the
grading and the supercommutativity of the products for `n = 2`, the identity `1`, and the product of
two elements for `n = 3`. -/

namespace Catalogue.Tests.KantorDoublesGrassmannPoisson

open Catalogue OpenTanuki Module

example : ∀ a b c : Fin 8, KantorDoublesGrassmannPoisson.tensor 2 ℚ a b c =
    (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]],
      ![![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]] :
      Fin 8 → Fin 8 → Fin 8 → ℚ) a b c := by
  decide +kernel

/-! The products respect the grading, and they are supercommutative:
`b a = (-1)^(p(a) p(b)) a b` for basis elements `a` and `b`. -/

example : ∀ a b c : Fin 8, KantorDoublesGrassmannPoisson.tensor 2 ℚ a b c ≠ 0 →
    KantorDoublesGrassmannPoisson.parity 2 c = KantorDoublesGrassmannPoisson.parity 2 a + KantorDoublesGrassmannPoisson.parity 2 b := by
  decide +kernel

example : ∀ a b c : Fin 8, KantorDoublesGrassmannPoisson.tensor 2 ℚ a b c =
    (if KantorDoublesGrassmannPoisson.parity 2 a = 1 ∧ KantorDoublesGrassmannPoisson.parity 2 b = 1 then -1 else 1) * KantorDoublesGrassmannPoisson.tensor 2 ℚ b a c := by
  decide +kernel

example : ∀ b : Fin 8, StructAlg.equivFun ((StructAlg.equivFun.symm (Pi.single 0 1) : KantorDoublesGrassmannPoisson 2 ℚ) *
    StructAlg.equivFun.symm (Pi.single b 1)) = Pi.single b 1 ∧ StructAlg.equivFun (StructAlg.equivFun.symm (Pi.single b 1) *
    (StructAlg.equivFun.symm (Pi.single 0 1) : KantorDoublesGrassmannPoisson 2 ℚ)) = Pi.single b 1 := by
  decide +kernel

example : StructAlg.equivFun (kantorDoubleGrassmannMultiplication 3 ℚ
    (![3, 3, -3, -3, -3, -1, 3, -2, 2, 3, 2, 3, -1, -1, 1, -2] : KantorDoublesGrassmannPoisson 3 ℚ) ![1, -3, 1, 2, -2, 0, 2, 0, 3, 2, 3, 1, -1, 1, 0, 1]) =
    ![16, 5, -10, -3, -13, -11, 21, -4, 11, 24, 0, 7, -9, 11, 29, 19] := by
  decide +kernel

end Catalogue.Tests.KantorDoublesGrassmannPoisson
