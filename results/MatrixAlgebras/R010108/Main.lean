import Catalogue.RankHelpers.MatrixCoordinates
import Catalogue.Maps.DiagonalPlusSkewTimesDenseMatrixMultiplication

/-! Over every commutative ring with the strong rank condition, the product of a diagonal-plus-skew
`n × n` matrix and a dense `n × p` matrix has tensor rank at most `n^2 p`: each entry
`(XY)_{ik} = ∑_j X_{ij} Y_{jk}` of the product is a sum of products of an entry of the first factor,
a linear form in its coordinates, and an entry of the second factor. -/

namespace MatrixAlgebras.R010108

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the product of a
diagonal-plus-skew `n × n` matrix and a dense `n × p` matrix over `R` has tensor rank at most
`n ^ 2 * p`. -/
theorem main (n p : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (diagonalPlusSkewTimesDenseMatrixMultiplication R n p) ≤ n ^ 2 * p :=
  (bilinearRank_shapeProduct_le _ _ n n p _ _).trans_eq (by ring)

end MatrixAlgebras.R010108
