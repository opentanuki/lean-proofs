import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.ToeplitzPlusHankelMatrixVectorProduct

/-! Over every commutative ring with the strong rank condition, the product of an `n × n`
Toeplitz-plus-Hankel matrix and a vector has tensor rank at most `n^2`, the product of the
dimensions of the vector and of the output. -/

namespace MatrixAlgebras.R010087

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the product of an `n × n`
Toeplitz-plus-Hankel matrix over `R` and a vector has tensor rank at most `n ^ 2`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (toeplitzPlusHankelMatrixVectorProduct R n hn) ≤ n ^ 2 :=
  (bilinearRank_pi_le_output_mul _).trans_eq (sq n).symm

end MatrixAlgebras.R010087
