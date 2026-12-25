import Catalogue.RankHelpers.BandPositions
import Catalogue.Maps.TridiagonalMatrixVectorProduct

/-! Over every commutative ring with the strong rank condition, the product of an `n × n`
tridiagonal matrix, `n ≥ 2`, and a vector has tensor rank at most `3n - 2`, the number of entries of
the matrix, each of which meets one coordinate of the vector. -/

namespace MatrixAlgebras.R010143

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, for `n ≥ 2`, the tridiagonal
matrix-vector product has tensor rank at most `3 * n - 2`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (tridiagonalMatrixVectorProduct R n) ≤ 3 * n - 2 := by
  have hl : (bandPositions n 1 1).length = 3 * n - 2 := by
    rw [length_bandPositions (by omega) (by omega)]
    omega
  rw [← hl]
  exact bilinearRank_bandMatrixVectorProduct_le n 1 1

end MatrixAlgebras.R010143
