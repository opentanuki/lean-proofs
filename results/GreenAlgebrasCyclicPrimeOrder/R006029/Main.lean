import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.RankHelpers.GreenAlgebrasCyclicPrimeOrder
/-! Over every nonzero commutative ring, multiplication in the Green algebra, for the cyclic group
of prime order `p`, has tensor rank at most `p²`. One product suffices for each of the `p²` pairs of
basis elements. -/

namespace GreenAlgebrasCyclicPrimeOrder.R006029

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, multiplication in the Green algebra has tensor rank at most `p²`. -/
theorem main (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (greenAlgebraMultiplication p R) ≤ p ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (greenAlgebraMultiplication p R)
  rw [finrank_eq_of_basis (GreenAlgebrasCyclicPrimeOrder.basis p R)] at h
  exact h.trans_eq (by ring)

end GreenAlgebrasCyclicPrimeOrder.R006029
