import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.ProjectiveGeometricAlgebra
import OpenTanuki.Algebra.NaiveBounds

/-! Over every commutative ring with the strong rank condition, the product of projective geometric
algebra `Cl_{3,0,1}` has tensor rank at most `256`, the square of the dimension: expanding both
factors in the basis of the algebra uses one product for each pair of basis elements. -/

namespace ProjectiveGeometricAlgebra.R010032

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the product of projective
geometric algebra `Cl_{3,0,1}` over `R` has tensor rank at most `256`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (projectiveGeometricAlgebraProduct R) ≤ 256 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := ProjectiveGeometricAlgebra R)
  rw [finrank_eq_of_basis (ProjectiveGeometricAlgebra.basis R)] at h
  exact h.trans_eq (by norm_num)

end ProjectiveGeometricAlgebra.R010032
