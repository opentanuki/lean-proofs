import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.SpacetimeAlgebra
import OpenTanuki.Algebra.NaiveBounds

/-! Over every commutative ring with the strong rank condition, the product of the spacetime algebra
`Cl_{1,3}` has tensor rank at most `256`, the square of the dimension: expanding both factors in the
basis of the algebra uses one product for each pair of basis elements. -/

namespace SpacetimeAlgebra.R010040

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the product of the spacetime
algebra `Cl_{1,3}` over `R` has tensor rank at most `256`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (spacetimeAlgebraProduct R) ≤ 256 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := SpacetimeAlgebra R)
  rw [finrank_eq_of_basis (SpacetimeAlgebra.basis R)] at h
  exact h.trans_eq (by norm_num)

end SpacetimeAlgebra.R010040
