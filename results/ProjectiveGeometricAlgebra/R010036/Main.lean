import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.ProjectiveGeometricAlgebra

/-! Over every commutative ring with the strong rank condition, the inner product of projective
geometric algebra `Cl_{3,0,1}` has tensor rank at most `256`, the square of the dimension: expanding
both arguments in the basis of blades uses one product for each pair of blades. -/

namespace ProjectiveGeometricAlgebra.R010036

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the inner product of projective
geometric algebra `Cl_{3,0,1}` over `R` has tensor rank at most `256`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (projectiveGeometricAlgebraInnerProduct R) ≤ 256 := by
  have h := bilinearRank_le_finrank_mul_finrank (projectiveGeometricAlgebraInnerProduct R)
  rw [finrank_eq_of_basis (ProjectiveGeometricAlgebra.basis R)] at h
  exact h.trans_eq (by norm_num)

end ProjectiveGeometricAlgebra.R010036
