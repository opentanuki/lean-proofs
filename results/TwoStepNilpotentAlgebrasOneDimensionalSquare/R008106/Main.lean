import Catalogue.RankHelpers.TwoStepNilpotentAlgebras
import Catalogue.TwoStepNilpotentAlgebrasOneDimensionalSquare

/-! Over every field `F`, multiplication in the two-step nilpotent algebra `N(B)` of dimension `d`
has tensor rank at most `d - 1`. Every product is a multiple of `z`, and `z` contributes nothing as
a left factor, so `x y = ∑_{i < d} x_i B(v_i, y) z` is a sum of `d - 1` products of linear forms. -/

namespace TwoStepNilpotentAlgebrasOneDimensionalSquare.R008106

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` and for every Gram matrix `B` of size `d - 1`, multiplication in `N(B)` has
tensor rank at most `d - 1`. -/
theorem main (d : ℕ) (hd : 0 < d) (F : Type*) [Field F] (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    bilinearRank (twoStepNilpotentMultiplication d F B) ≤ d - 1 :=
  TwoStepNilpotentAlgebras.algebraRank_le B hd

end TwoStepNilpotentAlgebrasOneDimensionalSquare.R008106
