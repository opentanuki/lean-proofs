import OpenTanuki.Algebra.NaiveBounds
import Catalogue.RookMonoidAlgebras

/-! Over every field `F`, the commutator `x y - y x` of the rook monoid algebra `F[R_n]` has tensor
rank at most `((n + 1) ^ n)²`. The basis is indexed by the elements of the monoid, and the elements
are partial maps of `{1, …, n}`, written as words of length `n` in the letters `0, …, n`, so there
are at most `(n + 1)^n` of them; one product for each pair of basis elements suffices. -/

namespace RookMonoidAlgebras.R008117

open OpenTanuki Catalogue Module

/-- `RookMonoidAlgebras n S` is a free `S`-module, with the declared basis. -/
local instance instFree (n : ℕ) (S : Type*) [Field S] : Module.Free S (RookMonoidAlgebras n S) :=
  Module.Free.of_basis (Catalogue.RookMonoidAlgebras.basis n S)

/-- `RookMonoidAlgebras n S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (n : ℕ) (S : Type*) [Field S] : Module.Finite S (RookMonoidAlgebras n S) :=
  Module.Finite.of_basis (Catalogue.RookMonoidAlgebras.basis n S)

/-- Over every field `F`, the commutator `x y - y x` of the rook monoid algebra `F[R_n]` has tensor
rank at most `((n + 1) ^ n)²`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (rookMonoidCommutator n F) ≤ ((n + 1) ^ n) * ((n + 1) ^ n) := by
  have h := bilinearRank_le_finrank_mul_finrank (rookMonoidCommutator n F)
  rw [finrank_eq_of_basis (Catalogue.RookMonoidAlgebras.basis n F)] at h
  have hl : (RookMonoidAlgebras.monoid n).elems.length ≤ (n + 1) ^ n := by
    show ((words (List.range (n + 1)) n).filter _).length ≤ _
    exact (List.length_filter_le _ _).trans (by rw [length_words, List.length_range])
  exact h.trans (Nat.mul_le_mul hl hl)

end RookMonoidAlgebras.R008117
