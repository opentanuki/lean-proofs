import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.CliffordRightContraction

/-! Over every commutative ring with the strong rank condition, the right contraction of the
Clifford algebra `Cl_{p,q}` has tensor rank at most `4^(p+q)`, the square of the dimension:
expanding both arguments in the basis of blades uses one product for each pair of blades. -/

namespace CliffordAlgebras.R010007

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the right contraction of the
Clifford algebra `Cl_{p,q}` over `R` has tensor rank at most `4 ^ (p + q)`. -/
theorem main (p q : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (cliffordRightContraction p q R) ≤ 4 ^ (p + q) := by
  have h := bilinearRank_le_finrank_mul_finrank (cliffordRightContraction p q R)
  rw [finrank_eq_of_basis (CliffordAlgebras.basis p q R)] at h
  exact h.trans_eq (by rw [← mul_pow]; norm_num)

end CliffordAlgebras.R010007
