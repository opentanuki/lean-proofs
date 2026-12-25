import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.KroneckerProduct

/-! Over every commutative ring with the strong rank condition, the Kronecker product of an `m × n`
and a `p × q` matrix has tensor rank at most `mnpq`, the product of the dimensions of the two
inputs. -/

namespace MatrixAlgebras.R010091

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the Kronecker product of an
`m × n` and a `p × q` matrix over `R` has tensor rank at most `m * n * p * q`. -/
theorem main (m n p q : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (kroneckerProduct R m n p q) ≤ m * n * p * q :=
  (bilinearRank_pi_le_mul _).trans_eq (by ring)

end MatrixAlgebras.R010091
