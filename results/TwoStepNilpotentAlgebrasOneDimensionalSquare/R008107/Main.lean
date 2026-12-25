import Catalogue.RankHelpers.TwoStepNilpotentAlgebras
import Catalogue.TwoStepNilpotentAlgebrasOneDimensionalSquare

/-! Over every field `F`, the commutator `x y - y x` of the two-step nilpotent algebra `N(B)` of
dimension `d` has tensor rank at most `d - 1`. Every commutator is a multiple of `z`, which commutes
with every element, so `x y - y x = ∑_{i < d} x_i (B - Bᵀ)(v_i, y) z` is a sum of `d - 1` products
of linear forms. -/

namespace TwoStepNilpotentAlgebrasOneDimensionalSquare.R008107

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` and for every Gram matrix `B` of size `d - 1`, the commutator of `N(B)` has
tensor rank at most `d - 1`. -/
theorem main (d : ℕ) (hd : 0 < d) (F : Type*) [Field F] (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    bilinearRank (twoStepNilpotentCommutator d F B) ≤ d - 1 :=
  TwoStepNilpotentAlgebras.commutator_le B hd

end TwoStepNilpotentAlgebrasOneDimensionalSquare.R008107
