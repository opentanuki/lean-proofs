import Catalogue.RankHelpers.TwoStepNilpotentAlgebras
import Catalogue.TwoStepNilpotentAlgebrasOneDimensionalSquare

/-! Over every field `F`, when the Gram matrix `B` is invertible, multiplication in the two-step
nilpotent algebra `N(B)` of dimension `d` has tensor rank at least `d - 1`. The first flattening of
the structure tensor has the Gram matrix `B` as the submatrix on the rows `v_i` and the columns
`(v_j, z)`, so it has rank at least `d - 1`. -/

namespace TwoStepNilpotentAlgebrasOneDimensionalSquare.R008108

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` and for every Gram matrix `B` of size `d - 1` with `det B ≠ 0`,
multiplication in `N(B)` has tensor rank at least `d - 1`. -/
theorem main (d : ℕ) (hd : 0 < d) (F : Type*) [Field F] (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F)
    (hB : B.det ≠ 0) : d - 1 ≤ bilinearRank (twoStepNilpotentMultiplication d F B) :=
  TwoStepNilpotentAlgebras.le_algebraRank B hd hB

end TwoStepNilpotentAlgebrasOneDimensionalSquare.R008108
