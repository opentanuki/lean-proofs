import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank
import Catalogue.Properties.TruncatedFreeAssociativeAlgebras

/-! Over every field `F`, multiplication in the truncated free associative algebra
`F⟨x_1, …, x_r⟩_{≤ d}` has tensor rank at least `2 D - 1`, where `D := ∑_{l ≤ d} r^l` is the
number of words of length at most `d`. The words form a basis, the words of positive length span
the only maximal ideal, and a local algebra of dimension `D` has multiplication rank at least
`2 D - 1` by the Alder–Strassen bound. -/

namespace TruncatedFreeAssociativeAlgebras.R009058

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F⟨x_1, …, x_r⟩_{≤ d}` has tensor rank at
least `2 ∑_{l ≤ d} r^l - 1`. -/
theorem main (r d : ℕ) (F : Type*) [Field F] :
    2 * (∑ l ∈ Finset.range (d + 1), r ^ l) - 1 ≤
      bilinearRank (truncatedFreeAssociativeMultiplication r d F) := by
  have : IsLocalRing (TruncatedFreeAssociativeAlgebras r d F) :=
    TruncatedFreeAssociativeAlgebras.isLocal r d F
  have h := algebraRank_alderStrassen_local F (TruncatedFreeAssociativeAlgebras r d F)
  have hdim : finrank F (TruncatedFreeAssociativeAlgebras r d F) =
      ∑ l ∈ Finset.range (d + 1), r ^ l := by
    rw [finrank_eq_of_basis (TruncatedFreeAssociativeAlgebras.basis r d F)]
    exact Fin.sum_univ_eq_sum_range (fun l => r ^ l) (d + 1)
  rw [hdim] at h
  exact h

end TruncatedFreeAssociativeAlgebras.R009058
