import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.OuterProductAndIndependentInnerProduct

/-! Over every commutative ring with the strong rank condition, the outer product `xy^T` of
`x ∈ R^a` and `y ∈ R^c` together with an independent inner product `u · v` of length `d` has tensor
rank at most `(a+d)(c+d)`, the product of the dimensions of its two inputs. -/

namespace MatrixAlgebras.R010098

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the map
`((x, u), (y, v)) ↦ (xyᵀ, u · v)` has tensor rank at most `(a + d) * (c + d)`. -/
theorem main (a c d : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (outerProductAndIndependentInnerProduct R a c d) ≤ (a + d) * (c + d) :=
  bilinearRank_pi_le_mul _

end MatrixAlgebras.R010098
