import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.ErdmannSchrollAlgebra

/-! Over every field `F`, the commutator `x y - y x` of the Erdmann-Schroll algebra `A_ES` has
tensor rank at most `30`: one product for each of the `30` pairs of basis elements that do not
commute, a number that `decide` counts over the integers. -/

namespace ErdmannSchrollAlgebra.R008100

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The structure constants of `A_ES` over the integers: `1` at `(i, j, k)` when the product of the `i`-th and `j`-th basis paths is the `k`-th, and `0` otherwise. -/
def Tz : Tensor 11 11 11 ℤ := fun i j k =>
  if ErdmannSchrollAlgebra.product i j = some k then 1 else 0

/-- The structure constants of the commutator over the integers. -/
def Cz : Tensor 11 11 11 ℤ := fun i j k => Tz i j k - Tz j i k

/-- Over every field `F`, the commutator `x y - y x` of the Erdmann-Schroll algebra `A_ES` has
tensor rank at most `30`. -/
theorem main (F : Type*) [Field F] :
    bilinearRank (erdmannSchrollCommutator F) ≤ 30 := by
  have hT : ∀ a b c, ErdmannSchrollAlgebra.tensor F a b c = (Tz a b c : F) := by
    intro a b c
    simp only [ErdmannSchrollAlgebra.tensor, HopfQuiverLocal.relTensor, Tz]
    split_ifs <;> simp
  have hcard : (Finset.univ.filter fun p : Fin 11 × Fin 11 => ∃ o, Cz p.1 p.2 o ≠ 0).card =
      30 := by
    decide +kernel
  rw [← hcard]
  show bilinearRank (LinearMap.mul F (ErdmannSchrollAlgebra F) - (LinearMap.mul F (ErdmannSchrollAlgebra F)).flip) ≤ _
  rw [bilinearRank_structAlg_commutator]
  exact tensorRank_le_card_int_support _ Cz fun a b c h => by
    rw [commutator_cast hT, show Tz a b c - Tz b a c = Cz a b c from rfl, h, Int.cast_zero]

end ErdmannSchrollAlgebra.R008100
