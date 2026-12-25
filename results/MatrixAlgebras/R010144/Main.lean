import Catalogue.RankHelpers.BandPositions
/-! Over every field, the product of an `n × n` band matrix with bandwidths `p, q ≤ n - 1` and one
with bandwidths `r, s ≤ n - 1` has tensor rank at least `n(p+q+1) - {p(p+1)}{2} - {q(q+1)}{2}`. The
entry `x_{ij}` of the first factor is the only entry that meets the diagonal entry `y_{jj}` of the
second factor in the entry `(i, j)` of the product, so the first flattening is injective. -/

namespace MatrixAlgebras.R010144

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, for bandwidths `p, q ≤ n - 1`, band matrix multiplication has tensor rank
at least `n * (p + q + 1) - p * (p + 1) / 2 - q * (q + 1) / 2`. -/
theorem main (n p q r s : ℕ) (hp : p ≤ n - 1) (hq : q ≤ n - 1) (F : Type*) [Field F] :
    n * (p + q + 1) - p * (p + 1) / 2 - q * (q + 1) / 2 ≤ bilinearRank (bandMatrixMultiplication F n p q r s) := by
  rw [← length_bandPositions hp hq]
  exact length_le_bilinearRank_bandMatrixMultiplication n p q r s hp hq

end MatrixAlgebras.R010144
