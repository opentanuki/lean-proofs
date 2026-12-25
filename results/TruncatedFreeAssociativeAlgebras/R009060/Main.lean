import OpenTanuki.Algebra.NaiveBounds
import Catalogue.TruncatedFreeAssociativeAlgebras

/-! Over every commutative ring with the strong rank condition, which every nonzero
commutative ring has, the commutator `[x, y] := xy - yx` of `R⟨x_1, …, x_r⟩_{≤ d}` has tensor rank
at most `D²`, where `D := ∑_{l ≤ d} r^l` is the number of words of length at most `d`: expanding
both arguments in the basis of words writes it with one multiplication for each pair of words. -/

namespace TruncatedFreeAssociativeAlgebras.R009060

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the commutator of
`R⟨x_1, …, x_r⟩_{≤ d}` has tensor rank at most `(∑_{l ≤ d} r^l)²`. -/
theorem main (r d : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (truncatedFreeAssociativeCommutator r d R) ≤
      (∑ l ∈ Finset.range (d + 1), r ^ l) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (truncatedFreeAssociativeCommutator r d R)
  have hdim : finrank R (TruncatedFreeAssociativeAlgebras r d R) =
      ∑ l ∈ Finset.range (d + 1), r ^ l := by
    rw [finrank_eq_of_basis (TruncatedFreeAssociativeAlgebras.basis r d R)]
    exact Fin.sum_univ_eq_sum_range (fun l => r ^ l) (d + 1)
  exact h.trans_eq (by rw [hdim]; ring)

end TruncatedFreeAssociativeAlgebras.R009060
