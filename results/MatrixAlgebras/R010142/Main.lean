import Catalogue.RankHelpers.BandPositions
import Catalogue.Maps.TridiagonalMatrixVectorProduct

/-! Over every field, the product of an `n × n` tridiagonal matrix, `n ≥ 2`, and a vector has tensor
rank at least `3n - 2`: each of the `3n - 2` entries `a_{ij}` is the only entry that meets `v_j` in
the coordinate `i` of the product. -/

namespace MatrixAlgebras.R010142

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, for `n ≥ 2`, the tridiagonal matrix-vector product has tensor rank at
least `3 * n - 2`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] :
    3 * n - 2 ≤ bilinearRank (tridiagonalMatrixVectorProduct F n) := by
  have hl : (bandPositions n 1 1).length = 3 * n - 2 := by
    rw [length_bandPositions (by omega) (by omega)]
    omega
  rw [← hl]
  exact length_le_bilinearRank_bandMatrixVectorProduct n 1 1

end MatrixAlgebras.R010142
