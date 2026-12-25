import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.CoordinateProducts

/-! Over every commutative ring with the strong rank condition, the homogeneous product of the free
monoid algebra on `k` letters in degrees `a` and `b` has tensor rank at most `k^a k^b = k^(a+b)`,
one product for each pair of words. -/

namespace FreeMonoidAlgebras.R010136

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the homogeneous product of the
free monoid algebra on `k` letters in degrees `a` and `b` has tensor rank at most `k ^ (a + b)`. -/
theorem main (k a b : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (freeMonoidAlgebraHomogeneousProduct k a b R) ≤ k ^ (a + b) :=
  (bilinearRank_pi_le_mul _).trans_eq (pow_add k a b).symm

end FreeMonoidAlgebras.R010136
