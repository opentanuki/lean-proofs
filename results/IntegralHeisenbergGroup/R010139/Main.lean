import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.IntegralHeisenbergGroup

/-! Over every commutative ring with the strong rank condition, the product of the group algebra of
the integral Heisenberg group on the elements supported on the box of `n^3` triples has tensor rank
at most `n^6`, one product for each pair of triples. -/

namespace IntegralHeisenbergGroup.R010139

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the truncated product of the
group algebra of `H_3(ℤ)` on the box of side `n` has tensor rank at most `n ^ 6`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (truncatedIntegralHeisenbergGroupAlgebraMultiplication n R) ≤ n ^ 6 :=
  (bilinearRank_pi_le_mul _).trans_eq (by ring)

end IntegralHeisenbergGroup.R010139
