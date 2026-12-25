import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.CoordinateProducts

/-! Over every commutative ring with the strong rank condition, the box product of the bicyclic
monoid algebra has tensor rank at most `n^4`, the product of the dimensions `n^2` of its two inputs.
-/

namespace BicyclicMonoidAlgebra.R010138

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the box product of the bicyclic
monoid algebra has tensor rank at most `n ^ 4`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (bicyclicMonoidAlgebraBoxProduct n R) ≤ n ^ 4 :=
  (bilinearRank_pi_le_mul _).trans_eq (by ring)

end BicyclicMonoidAlgebra.R010138
