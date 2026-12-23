import Catalogue.SpecialLinearLieAlgebras
import Mathlib.Algebra.Field.ZMod

/-! Checks of the special linear Lie algebra definitions against the records O000200, M000450,
M000700, and M000950. The structure constants of `sl_3` and the bracket of two sample elements of
`sl_3(ℚ)` are compared with commutators of the basis matrices `E_ij` (lexicographic), `H_1`, `H_2`
whose coordinates are found outside Lean by solving linear systems. The Killing form is compared
with `tr(ad_x ad_y)` computed outside Lean, which equals `2n tr(xy)`, for `n = 2` and `n = 3`, and
the `p`-map with matrix powers over `ZMod 3` for `n = 2` and over `ZMod 2` for `n = 3`. -/

namespace Catalogue.Tests.SpecialLinearLieAlgebras

open Catalogue OpenTanuki MvPolynomial

example : OpenTanuki.Tensor.slBracket ℤ 3 = fun a b c =>
    (![![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![-2, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0]], ![![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, -2, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0]], ![![2, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, -2, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]] : Fin 8 → Fin 8 → Fin 8 → ℤ) a b c := by
  decide +kernel

/-- A sample element of `sl_3(ℚ)`. -/
abbrev x : SpecialLinearLieAlgebras 3 ℚ := StructAlg.equivFun.symm fun k => ((![1, 2, -1, 3, 2, -2, 1, 1] : Fin 8 → ℤ) k : ℚ)

/-- A sample element of `sl_3(ℚ)`. -/
abbrev y : SpecialLinearLieAlgebras 3 ℚ := StructAlg.equivFun.symm fun k => ((![2, -1, 1, 0, 3, 1, 1, -1] : Fin 8 → ℤ) k : ℚ)

example : (StructAlg.equivFun (specialLinearLieBracket 3 ℚ x y) : Fin 8 → ℚ) =
    fun k => ((![-1, -8, 5, 8, -7, 6, 11, 11] : Fin 8 → ℤ) k : ℚ) := by
  decide +kernel

/-! The Killing form. -/

example : specialLinearLieKillingForm 2 ℚ (StructAlg.equivFun.symm fun k => ((![1, 2, -1] : Fin 3 → ℤ) k : ℚ))
    (StructAlg.equivFun.symm fun k => ((![3, -1, 2] : Fin 3 → ℤ) k : ℚ)) 0 = 4 := by
  rw [specialLinearLieKillingForm_apply]
  decide +kernel

example : specialLinearLieKillingForm 3 ℚ x y 0 = 36 := by
  rw [specialLinearLieKillingForm_apply]
  decide +kernel

/-! The `p`-map. -/

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

example : ∀ k, eval (![1, 1, 2] : Fin 3 → ZMod 3) (specialLinearLiePMap 2 3 (ZMod 3) k) =
    (![2, 2, 1] : Fin 3 → ZMod 3) k := by
  intro k
  refine (eval_specialLinearLiePMap _ k).trans ?_
  revert k
  decide +kernel

example : ∀ k, eval (![1, 0, 1, 1, 0, 1, 1, 0] : Fin 8 → ZMod 2) (specialLinearLiePMap 3 2 (ZMod 2) k) =
    (![0, 1, 0, 1, 1, 1, 0, 1] : Fin 8 → ZMod 2) k := by
  intro k
  refine (eval_specialLinearLiePMap _ k).trans ?_
  revert k
  decide +kernel

end Catalogue.Tests.SpecialLinearLieAlgebras
