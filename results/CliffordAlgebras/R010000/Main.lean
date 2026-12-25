import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.CliffordAlgebras
import OpenTanuki.Algebra.NaiveBounds

/-! Over every field, the Clifford product of the Clifford algebra `Cl_{p,q}` has tensor rank at
least `2^(p+q)`. The algebra is associative with an identity and has dimension `2^(p+q)`, so every
element is a product with the identity and the values of the product span the algebra. -/

namespace CliffordAlgebras.R010000

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the Clifford product of the Clifford algebra `Cl_{p,q}` over `F` has
tensor rank at least `2 ^ (p + q)`, the dimension of the algebra. -/
theorem main (p q : ℕ) (F : Type*) [Field F] :
    2 ^ (p + q) ≤ bilinearRank (cliffordProduct p q F) := by
  have h := finrank_le_algebraRank F (CliffordAlgebras p q F)
  rw [finrank_eq_of_basis (CliffordAlgebras.basis p q F)] at h
  exact h

end CliffordAlgebras.R010000
