import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.DegenerateCliffordAlgebras
import OpenTanuki.Algebra.NaiveBounds

/-! Over every commutative ring with the strong rank condition, the product of the degenerate
Clifford algebra `Cl_{p,q,r}` has tensor rank at most `4^(p+q+r)`, the square of the dimension:
expanding both factors in the basis of the algebra uses one product for each pair of basis elements.
-/

namespace DegenerateCliffordAlgebras.R010014

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the product of the degenerate
Clifford algebra `Cl_{p,q,r}` over `R` has tensor rank at most `4 ^ (p + q + r)`. -/
theorem main (p q r : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (degenerateCliffordProduct p q r R) ≤ 4 ^ (p + q + r) := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := DegenerateCliffordAlgebras p q r R)
  rw [finrank_eq_of_basis (DegenerateCliffordAlgebras.basis p q r R)] at h
  exact h.trans_eq (by rw [← mul_pow]; norm_num)

end DegenerateCliffordAlgebras.R010014
