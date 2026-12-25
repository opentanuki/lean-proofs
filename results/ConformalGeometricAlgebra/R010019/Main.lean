import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.ConformalGeometricAlgebra
import OpenTanuki.Algebra.NaiveBounds

/-! Over every field, the product of conformal geometric algebra `Cl_{4,1}` has tensor rank at least
`32`. The algebra is associative with an identity and has dimension `32`, so every element is a
product with the identity and the values of the product span the algebra. -/

namespace ConformalGeometricAlgebra.R010019

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of conformal geometric algebra `Cl_{4,1}` over `F` has tensor
rank at least `32`, the dimension of the algebra. -/
theorem main (F : Type*) [Field F] :
    32 ≤ bilinearRank (conformalGeometricAlgebraProduct F) := by
  have h := finrank_le_algebraRank F (ConformalGeometricAlgebra F)
  rw [finrank_eq_of_basis (ConformalGeometricAlgebra.basis F)] at h
  exact h

end ConformalGeometricAlgebra.R010019
