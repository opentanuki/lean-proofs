import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ComplexReflectionGroupAlgebras
import Catalogue.RankHelpers.ComplexReflectionGroups
/-! Over every nonzero commutative ring, the commutator `(x, y) ↦ x y - y x` of `R[G(m, p, n)]`, for
the complex reflection group `G(m, p, n)` with `p ∣ m` and `n ≥ 1`, has tensor rank at most
`(m^n n!/p)²`. One product suffices for each of the `(m^n n!/p)²` pairs of basis elements. -/

namespace ComplexReflectionGroupAlgebras.R006114

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, the commutator `(x, y) ↦ x y - y x` of `R[G(m, p, n)]`, for `p ∣ m` and `n ≥ 1`,
has tensor rank at most `(m^n n!/p)²`. -/
theorem main (m p n : ℕ) [NeZero m] [Fact (p ∣ m)] (hn : 1 ≤ n) (R : Type*) [CommRing R]
    [StrongRankCondition R] :
    bilinearRank (complexReflectionGroupAlgebraCommutator m p n R) ≤
      (m ^ n * n.factorial / p) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (complexReflectionGroupAlgebraCommutator m p n R)
  rw [finrank_monoidAlgebra, ComplexReflectionGroups.natCard_eq m p n hn] at h
  exact h.trans_eq (by ring)

end ComplexReflectionGroupAlgebras.R006114
