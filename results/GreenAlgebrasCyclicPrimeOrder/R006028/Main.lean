import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.RankHelpers.GreenAlgebrasCyclicPrimeOrder
/-! Over every field, multiplication in the Green algebra, for the cyclic group of prime order `p`,
has tensor rank at least `p`. The algebra is unital of dimension `p`, so every element is the
product of the identity with itself, and the values of multiplication span the whole algebra. -/

namespace GreenAlgebrasCyclicPrimeOrder.R006028

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Green algebra has tensor rank at least `p`. -/
theorem main (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] :
    p ≤ bilinearRank (greenAlgebraMultiplication p F) := by
  have h := finrank_le_algebraRank F (GreenAlgebrasCyclicPrimeOrder p F)
  rw [finrank_eq_of_basis (GreenAlgebrasCyclicPrimeOrder.basis p F)] at h
  exact h

end GreenAlgebrasCyclicPrimeOrder.R006028
