import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.ErdmannSchrollAlgebra

/-! Over every field `F`, multiplication in the Erdmann-Schroll algebra `A_ES` has tensor rank at
most `33`: one product for each of the `33` pairs of basis elements with a nonzero product, a number
that `decide` counts over the integers. -/

namespace ErdmannSchrollAlgebra.R008099

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The structure constants of `A_ES` over the integers: `1` at `(i, j, k)` when the product of the `i`-th and `j`-th basis paths is the `k`-th, and `0` otherwise. -/
def Tz : Tensor 11 11 11 ℤ := fun i j k =>
  if ErdmannSchrollAlgebra.product i j = some k then 1 else 0

/-- Over every field `F`, multiplication in the Erdmann-Schroll algebra `A_ES` has tensor rank at
most `33`. -/
theorem main (F : Type*) [Field F] :
    bilinearRank (erdmannSchrollMultiplication F) ≤ 33 := by
  have hT : ∀ a b c, ErdmannSchrollAlgebra.tensor F a b c = (Tz a b c : F) := by
    intro a b c
    simp only [ErdmannSchrollAlgebra.tensor, HopfQuiverLocal.relTensor, Tz]
    split_ifs <;> simp
  have hcard : (Finset.univ.filter fun p : Fin 11 × Fin 11 => ∃ o, Tz p.1 p.2 o ≠ 0).card =
      33 := by
    decide +kernel
  rw [← hcard]
  show algebraRank F (ErdmannSchrollAlgebra F) ≤ _
  rw [algebraRank_structAlg]
  exact tensorRank_le_card_int_support _ Tz fun a b c h => by rw [hT, h, Int.cast_zero]

end ErdmannSchrollAlgebra.R008099
