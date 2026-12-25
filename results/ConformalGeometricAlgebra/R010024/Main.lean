import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.ConformalGeometricAlgebra

/-! Over every commutative ring with the strong rank condition, the left contraction of conformal
geometric algebra `Cl_{4,1}` has tensor rank at most `1024`, the square of the dimension: expanding
both arguments in the basis of blades uses one product for each pair of blades. -/

namespace ConformalGeometricAlgebra.R010024

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the left contraction of
conformal geometric algebra `Cl_{4,1}` over `R` has tensor rank at most `1024`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (conformalGeometricAlgebraLeftContraction R) ≤ 1024 := by
  have h := bilinearRank_le_finrank_mul_finrank (conformalGeometricAlgebraLeftContraction R)
  rw [finrank_eq_of_basis (ConformalGeometricAlgebra.basis R)] at h
  exact h.trans_eq (by norm_num)

end ConformalGeometricAlgebra.R010024
