import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.DegenerateCliffordAlgebras
import OpenTanuki.Algebra.NaiveBounds

/-! Over every field, the product of the degenerate Clifford algebra `Cl_{p,q,r}` has tensor rank at
least `2^(p+q+r)`. The algebra is associative with an identity and has dimension `2^(p+q+r)`, so
every element is a product with the identity and the values of the product span the algebra. -/

namespace DegenerateCliffordAlgebras.R010013

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of the degenerate Clifford algebra `Cl_{p,q,r}` over `F` has
tensor rank at least `2 ^ (p + q + r)`, the dimension of the algebra. -/
theorem main (p q r : ℕ) (F : Type*) [Field F] :
    2 ^ (p + q + r) ≤ bilinearRank (degenerateCliffordProduct p q r F) := by
  have h := finrank_le_algebraRank F (DegenerateCliffordAlgebras p q r F)
  rw [finrank_eq_of_basis (DegenerateCliffordAlgebras.basis p q r F)] at h
  exact h

end DegenerateCliffordAlgebras.R010013
