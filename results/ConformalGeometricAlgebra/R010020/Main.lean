import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.ConformalGeometricAlgebra
import OpenTanuki.Algebra.NaiveBounds

/-! Over every commutative ring with the strong rank condition, the product of conformal geometric
algebra `Cl_{4,1}` has tensor rank at most `1024`, the square of the dimension: expanding both
factors in the basis of the algebra uses one product for each pair of basis elements. -/

namespace ConformalGeometricAlgebra.R010020

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the product of conformal
geometric algebra `Cl_{4,1}` over `R` has tensor rank at most `1024`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (conformalGeometricAlgebraProduct R) ≤ 1024 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := ConformalGeometricAlgebra R)
  rw [finrank_eq_of_basis (ConformalGeometricAlgebra.basis R)] at h
  exact h.trans_eq (by norm_num)

end ConformalGeometricAlgebra.R010020
