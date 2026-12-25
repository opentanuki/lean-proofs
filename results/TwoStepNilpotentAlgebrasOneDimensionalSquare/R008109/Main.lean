import Catalogue.RankHelpers.TwoStepNilpotentAlgebras
import Catalogue.TwoStepNilpotentAlgebrasOneDimensionalSquare

/-! Over every field `F`, when `B - Bᵀ` is invertible, the commutator `x y - y x` of the two-step
nilpotent algebra `N(B)` of dimension `d` has tensor rank at least `d - 1`. The first flattening of
the commutator tensor has `B - Bᵀ` as the submatrix on the rows `v_i` and the columns `(v_j, z)`, so
it has rank at least `d - 1`. -/

namespace TwoStepNilpotentAlgebrasOneDimensionalSquare.R008109

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` and for every Gram matrix `B` of size `d - 1` with `det (B - Bᵀ) ≠ 0`, the
commutator of `N(B)` has tensor rank at least `d - 1`. -/
theorem main (d : ℕ) (hd : 0 < d) (F : Type*) [Field F] (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F)
    (hB : (B - B.transpose).det ≠ 0) : d - 1 ≤ bilinearRank (twoStepNilpotentCommutator d F B) :=
  TwoStepNilpotentAlgebras.le_commutator B hd hB

end TwoStepNilpotentAlgebrasOneDimensionalSquare.R008109
