import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.SpacetimeAlgebra
import OpenTanuki.Algebra.NaiveBounds

/-! Over every field, the product of the spacetime algebra `Cl_{1,3}` has tensor rank at least `16`.
The algebra is associative with an identity and has dimension `16`, so every element is a product
with the identity and the values of the product span the algebra. -/

namespace SpacetimeAlgebra.R010039

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of the spacetime algebra `Cl_{1,3}` over `F` has tensor rank
at least `16`, the dimension of the algebra. -/
theorem main (F : Type*) [Field F] :
    16 ≤ bilinearRank (spacetimeAlgebraProduct F) := by
  have h := finrank_le_algebraRank F (SpacetimeAlgebra F)
  rw [finrank_eq_of_basis (SpacetimeAlgebra.basis F)] at h
  exact h

end SpacetimeAlgebra.R010039
