import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.ProjectiveGeometricAlgebra

/-! Over every commutative ring with the strong rank condition, the regressive product of projective
geometric algebra `Cl_{3,0,1}` has tensor rank at most `256`, the square of the dimension `16`. -/

namespace ProjectiveGeometricAlgebra.R010038

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the regressive product of
projective geometric algebra over `R` has tensor rank at most `256`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (projectiveGeometricAlgebraRegressiveProduct R) ≤ 256 := by
  have h := bilinearRank_le_finrank_mul_finrank (projectiveGeometricAlgebraRegressiveProduct R)
  rw [finrank_eq_of_basis (ProjectiveGeometricAlgebra.basis R)] at h
  exact h

end ProjectiveGeometricAlgebra.R010038
