import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.MultivariatePolynomialMultiplication

/-! Over every commutative ring with the strong rank condition, the product of a polynomial in `r`
variables of degree less than `m` in each variable and one of degree less than `n` in each variable
has tensor rank at most `m^r n^r`, one product for each pair of coefficients. -/

namespace MultivariatePolynomialMultiplication.R010155

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multivariate polynomial
multiplication has tensor rank at most `m ^ r * n ^ r`. -/
theorem main (r m n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (multivariatePolynomialMultiplication r m n R) ≤ m ^ r * n ^ r :=
  bilinearRank_pi_le_mul _

end MultivariatePolynomialMultiplication.R010155
