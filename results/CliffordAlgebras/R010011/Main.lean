import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.CliffordScalarProduct

/-! Over every commutative ring with the strong rank condition, the scalar product of the Clifford
algebra `Cl_{p,q}` has tensor rank at most `2^(p+q)`: its value has one coordinate, and a bilinear
map with inputs of dimension `m` and output of dimension `k` has rank at most `mk`. -/

namespace CliffordAlgebras.R010011

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the scalar product of
`Cl_{p,q}(R)` has tensor rank at most `2 ^ (p + q)`. -/
theorem main (p q : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (cliffordScalarProduct p q R) ≤ 2 ^ (p + q) := by
  have h := bilinearRank_le_finrank_mul_finrank_output (cliffordScalarProduct p q R)
  rw [finrank_eq_of_basis (CliffordAlgebras.basis p q R), Module.finrank_fin_fun, mul_one] at h
  exact h

end CliffordAlgebras.R010011
