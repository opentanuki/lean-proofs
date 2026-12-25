import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.SpacetimeAlgebra

/-! Over every commutative ring with the strong rank condition, the inner product of the spacetime
algebra `Cl_{1,3}` has tensor rank at most `256`, the square of the dimension: expanding both
arguments in the basis of blades uses one product for each pair of blades. -/

namespace SpacetimeAlgebra.R010044

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the inner product of the
spacetime algebra `Cl_{1,3}` over `R` has tensor rank at most `256`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (spacetimeAlgebraInnerProduct R) ≤ 256 := by
  have h := bilinearRank_le_finrank_mul_finrank (spacetimeAlgebraInnerProduct R)
  rw [finrank_eq_of_basis (SpacetimeAlgebra.basis R)] at h
  exact h.trans_eq (by norm_num)

end SpacetimeAlgebra.R010044
