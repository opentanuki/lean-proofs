import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.PolynomialMultiplication

/-! Over every commutative ring with the strong rank condition, the product of a polynomial with `m`
coefficients and one with `n` coefficients has tensor rank at most `mn`, the product of the
dimensions of the two inputs. -/

namespace PolynomialMultiplication.R010149

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, polynomial multiplication has
tensor rank at most `m * n`. -/
theorem main (m n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (polynomialMultiplication m n R) ≤ m * n :=
  bilinearRank_pi_le_mul _

end PolynomialMultiplication.R010149
