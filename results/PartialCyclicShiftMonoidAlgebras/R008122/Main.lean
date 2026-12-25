import OpenTanuki.Algebra.NaiveBounds
import Catalogue.PartialCyclicShiftMonoidAlgebras

/-! Over every field `F`, multiplication in the partial cyclic shift monoid algebra `F[PCS_n]` has
tensor rank at most `((n + 1) ^ n)²`. The basis is indexed by the elements of the monoid, and the
elements are partial maps of `{1, …, n}`, written as words of length `n` in the letters `0, …, n`,
so there are at most `(n + 1)^n` of them; one product for each pair of basis elements suffices. -/

namespace PartialCyclicShiftMonoidAlgebras.R008122

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the partial cyclic shift monoid algebra `F[PCS_n]` has
tensor rank at most `((n + 1) ^ n)²`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (partialCyclicShiftMonoidMultiplication n F) ≤ ((n + 1) ^ n) * ((n + 1) ^ n) := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := PartialCyclicShiftMonoidAlgebras n F)
  rw [finrank_eq_of_basis (Catalogue.PartialCyclicShiftMonoidAlgebras.basis n F)] at h
  have hl : (PartialCyclicShiftMonoidAlgebras.elems n).length ≤ (n + 1) ^ n := by
    show ((words (List.range (n + 1)) n).filter _).length ≤ _
    exact (List.length_filter_le _ _).trans (by rw [length_words, List.length_range])
  exact h.trans (Nat.mul_le_mul hl hl)

end PartialCyclicShiftMonoidAlgebras.R008122
