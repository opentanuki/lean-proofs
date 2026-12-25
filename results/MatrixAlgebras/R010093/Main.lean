import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.SymmetricMatrixVectorProduct

/-! Over every commutative ring with the strong rank condition, the product of a symmetric `n × n`
matrix and a vector has tensor rank at most `n^2`, the product of the dimensions of the vector and
of the output. -/

namespace MatrixAlgebras.R010093

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the product of a symmetric
`n × n` matrix over `R` and a vector has tensor rank at most `n ^ 2`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (symmetricMatrixVectorProduct R n) ≤ n ^ 2 :=
  (bilinearRank_pi_le_output_mul _).trans_eq (sq n).symm

end MatrixAlgebras.R010093
