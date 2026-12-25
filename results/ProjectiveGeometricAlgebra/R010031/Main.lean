import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.ProjectiveGeometricAlgebra
import OpenTanuki.Algebra.NaiveBounds

/-! Over every field, the product of projective geometric algebra `Cl_{3,0,1}` has tensor rank at
least `16`. The algebra is associative with an identity and has dimension `16`, so every element is
a product with the identity and the values of the product span the algebra. -/

namespace ProjectiveGeometricAlgebra.R010031

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of projective geometric algebra `Cl_{3,0,1}` over `F` has
tensor rank at least `16`, the dimension of the algebra. -/
theorem main (F : Type*) [Field F] :
    16 ≤ bilinearRank (projectiveGeometricAlgebraProduct F) := by
  have h := finrank_le_algebraRank F (ProjectiveGeometricAlgebra F)
  rw [finrank_eq_of_basis (ProjectiveGeometricAlgebra.basis F)] at h
  exact h

end ProjectiveGeometricAlgebra.R010031
