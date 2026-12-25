import Catalogue.RankHelpers.BandPositions
/-! Over every field, the product of an `n × n` band matrix with lower bandwidth `p` and upper
bandwidth `q`, both at most `n - 1`, and a vector has tensor rank at least
`n(p+q+1) - {p(p+1)}{2} - {q(q+1)}{2}`. The entry `a_{ij}` of the band is the only entry that meets
`v_j` in the coordinate `i` of the product, so the first flattening is injective, and the band has
`n(p+q+1) - {p(p+1)}{2} - {q(q+1)}{2}` positions. -/

namespace MatrixAlgebras.R010140

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, for bandwidths `p, q ≤ n - 1`, the band matrix-vector product has tensor
rank at least `n * (p + q + 1) - p * (p + 1) / 2 - q * (q + 1) / 2`. -/
theorem main (n p q : ℕ) (hp : p ≤ n - 1) (hq : q ≤ n - 1) (F : Type*) [Field F] :
    n * (p + q + 1) - p * (p + 1) / 2 - q * (q + 1) / 2 ≤ bilinearRank (bandMatrixVectorProduct F n p q) := by
  rw [← length_bandPositions hp hq]
  exact length_le_bilinearRank_bandMatrixVectorProduct n p q

end MatrixAlgebras.R010140
