import Catalogue.RankHelpers.BandPositions
/-! Over every commutative ring with the strong rank condition, the product of an `n × n` band
matrix with bandwidths `p, q ≤ n - 1` and a vector has tensor rank at most
`n(p+q+1) - {p(p+1)}{2} - {q(q+1)}{2}`, the number of entries `a_{ij}` in the band, each of which
meets only the coordinate `v_j`. -/

namespace MatrixAlgebras.R010141

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, for bandwidths `p, q ≤ n - 1`,
the band matrix-vector product has tensor rank at most
`n * (p + q + 1) - p * (p + 1) / 2 - q * (q + 1) / 2`. -/
theorem main (n p q : ℕ) (hp : p ≤ n - 1) (hq : q ≤ n - 1) (R : Type*) [CommRing R]
    [StrongRankCondition R] :
    bilinearRank (bandMatrixVectorProduct R n p q) ≤ n * (p + q + 1) - p * (p + 1) / 2 - q * (q + 1) / 2 := by
  rw [← length_bandPositions hp hq]
  exact bilinearRank_bandMatrixVectorProduct_le n p q

end MatrixAlgebras.R010141
