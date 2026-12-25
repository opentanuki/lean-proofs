import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.ToeplitzTimesDenseMatrixMultiplication

/-! Over every commutative ring with the strong rank condition, the product of an `n × n` Toeplitz
matrix, given by its `2n - 1` diagonal values, and a dense `n × p` matrix has tensor rank at most
`(2n-1)np`, the product of the dimensions of the two inputs. -/

namespace MatrixAlgebras.R010102

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the product of an `n × n`
Toeplitz matrix over `R` and a dense `n × p` matrix has tensor rank at most `(2 * n - 1) * n * p`.
-/
theorem main (n p : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (toeplitzTimesDenseMatrixMultiplication R n p) ≤ (2 * n - 1) * n * p :=
  (bilinearRank_pi_le_mul _).trans_eq (by ring)

end MatrixAlgebras.R010102
