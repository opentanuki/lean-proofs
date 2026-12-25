import Catalogue.RankHelpers.BandPositions
/-! Over every commutative ring with the strong rank condition, the product of an `n × n` band
matrix with bandwidths `p, q ≤ n - 1` and one with bandwidths `r, s ≤ n - 1` has tensor rank at most
the product of the dimensions of the two inputs, the numbers of positions of the two bands. -/

namespace MatrixAlgebras.R010145

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, for bandwidths at most `n - 1`,
band matrix multiplication has tensor rank at most the product of the numbers of positions of the
two bands. -/
theorem main (n p q r s : ℕ) (hp : p ≤ n - 1) (hq : q ≤ n - 1) (hr : r ≤ n - 1) (hs : s ≤ n - 1)
    (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (bandMatrixMultiplication R n p q r s) ≤
      (n * (p + q + 1) - p * (p + 1) / 2 - q * (q + 1) / 2) * (n * (r + s + 1) - r * (r + 1) / 2 - s * (s + 1) / 2) := by
  rw [← length_bandPositions hp hq, ← length_bandPositions hr hs]
  exact bilinearRank_pi_le_mul _

end MatrixAlgebras.R010145
