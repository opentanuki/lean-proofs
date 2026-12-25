import Catalogue.RankHelpers.BandPositions
import Catalogue.Maps.TridiagonalMatrixMultiplication

/-! Over every commutative ring with the strong rank condition, the product of two `n × n`
tridiagonal matrices, `n ≥ 2`, has tensor rank at most `(3n - 2)^2`, the product of the dimensions
of the two inputs. -/

namespace MatrixAlgebras.R010147

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, for `n ≥ 2`, tridiagonal matrix
multiplication has tensor rank at most `(3 * n - 2) ^ 2`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (tridiagonalMatrixMultiplication R n) ≤ (3 * n - 2) ^ 2 := by
  have hl : (bandPositions n 1 1).length = 3 * n - 2 := by
    rw [length_bandPositions (by omega) (by omega)]
    omega
  rw [sq, ← hl]
  exact bilinearRank_pi_le_mul _

end MatrixAlgebras.R010147
