import Catalogue.RankHelpers.MatrixCoordinates
import Catalogue.Maps.UpperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication

/-! Over every commutative ring with the strong rank condition, the product of an upper triangular
`n × n` matrix and a zero-diagonal skew-symmetric `n × n` matrix has tensor rank at most `n^3`: each
entry `(XY)_{ik} = ∑_j X_{ij} Y_{jk}` of the product is a sum of products of an entry of the first
factor, a linear form in its coordinates, and an entry of the second factor. -/

namespace MatrixAlgebras.R010126

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the product of an upper
triangular `n × n` matrix and a zero-diagonal skew-symmetric `n × n` matrix over `R` has tensor rank
at most `n ^ 3`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (upperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication R n) ≤ n ^ 3 :=
  (bilinearRank_shapeProduct_le _ _ n n n _ _).trans_eq (by ring)

end MatrixAlgebras.R010126
