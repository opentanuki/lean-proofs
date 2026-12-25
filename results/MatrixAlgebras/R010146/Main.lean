import Catalogue.RankHelpers.BandPositions
import Catalogue.Maps.TridiagonalMatrixMultiplication

/-! Over every field, the product of two `n × n` tridiagonal matrices, `n ≥ 2`, has tensor rank at
least `3n - 2`: each entry `x_{ij}` of the first factor is the only entry that meets the diagonal
entry `y_{jj}` of the second factor in the entry `(i, j)` of the product. -/

namespace MatrixAlgebras.R010146

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, for `n ≥ 2`, tridiagonal matrix multiplication has tensor rank at least
`3 * n - 2`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] :
    3 * n - 2 ≤ bilinearRank (tridiagonalMatrixMultiplication F n) := by
  have hl : (bandPositions n 1 1).length = 3 * n - 2 := by
    rw [length_bandPositions (by omega) (by omega)]
    omega
  rw [← hl]
  exact length_le_bilinearRank_bandMatrixMultiplication n 1 1 1 1 (by omega) (by omega)

end MatrixAlgebras.R010146
