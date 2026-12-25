import OpenTanuki.Algebra.NaiveBounds
import Catalogue.PartialRotationMonoidAlgebras

/-! Over every field `F`, multiplication in the partial rotation monoid algebra `F[PRot_n]` has
tensor rank at most `((n + 1) ^ n)²`. The basis is indexed by the elements of the monoid, and the
elements are partial maps of `{1, …, n}`, written as words of length `n` in the letters `0, …, n`,
so there are at most `(n + 1)^n` of them; one product for each pair of basis elements suffices. -/

namespace PartialRotationMonoidAlgebras.R008120

open OpenTanuki Catalogue Module

/-- `PartialRotationMonoidAlgebras n S` is a free `S`-module, with the declared basis. -/
local instance instFree (n : ℕ) [NeZero n] (S : Type*) [Field S] : Module.Free S (PartialRotationMonoidAlgebras n S) :=
  Module.Free.of_basis (Catalogue.PartialRotationMonoidAlgebras.basis n S)

/-- `PartialRotationMonoidAlgebras n S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (n : ℕ) [NeZero n] (S : Type*) [Field S] : Module.Finite S (PartialRotationMonoidAlgebras n S) :=
  Module.Finite.of_basis (Catalogue.PartialRotationMonoidAlgebras.basis n S)

/-- Over every field `F`, multiplication in the partial rotation monoid algebra `F[PRot_n]` has
tensor rank at most `((n + 1) ^ n)²`. -/
theorem main (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    bilinearRank (partialRotationMonoidMultiplication n F) ≤ ((n + 1) ^ n) * ((n + 1) ^ n) := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := PartialRotationMonoidAlgebras n F)
  rw [finrank_eq_of_basis (Catalogue.PartialRotationMonoidAlgebras.basis n F)] at h
  have hl : (PartialRotationMonoidAlgebras.monoid n).elems.length ≤ (n + 1) ^ n := by
    show ((words (List.range (n + 1)) n).filter _).length ≤ _
    exact (List.length_filter_le _ _).trans (by rw [length_words, List.length_range])
  exact h.trans (Nat.mul_le_mul hl hl)

end PartialRotationMonoidAlgebras.R008120
