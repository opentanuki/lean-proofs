import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.HankelMatrixVectorProduct

/-! Over every commutative ring with the strong rank condition, the product of an `m × n` Hankel
matrix and a vector has tensor rank at most `mn`, the product of the dimensions of the vector and of
the output. -/

namespace MatrixAlgebras.R010085

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the product of an `m × n` Hankel
matrix over `R` and a vector has tensor rank at most `m * n`. -/
theorem main (m n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (hankelMatrixVectorProduct R m n) ≤ m * n :=
  (bilinearRank_pi_le_output_mul _).trans_eq (Nat.mul_comm n m)

end MatrixAlgebras.R010085
