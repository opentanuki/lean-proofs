import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.CliffordCommutator

/-! Over every commutative ring with the strong rank condition, the commutator `xy - yx` of the
Clifford algebra `Cl_{p,q}` has tensor rank at most `4^(p+q)`, the square of the dimension. -/

namespace CliffordAlgebras.R010012

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the commutator of `Cl_{p,q}(R)`
has tensor rank at most `4 ^ (p + q)`. -/
theorem main (p q : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (cliffordCommutator p q R) ≤ 4 ^ (p + q) := by
  have h := bilinearRank_le_finrank_mul_finrank (cliffordCommutator p q R)
  rw [finrank_eq_of_basis (CliffordAlgebras.basis p q R)] at h
  exact h.trans_eq (by rw [← mul_pow]; norm_num)

end CliffordAlgebras.R010012
