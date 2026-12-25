import OpenTanuki.Algebra.NaiveBounds
import Catalogue.PlanarRookMonoidAlgebras

/-! Over every field `F`, the commutator `x y - y x` of the planar rook monoid algebra `F[𝒫_n]` has
tensor rank at most `((n + 1) ^ n)²`. The basis is indexed by the elements of the monoid, and the
elements are partial maps of `{1, …, n}`, written as words of length `n` in the letters `0, …, n`,
so there are at most `(n + 1)^n` of them; one product for each pair of basis elements suffices. -/

namespace PlanarRookMonoidAlgebras.R008119

open OpenTanuki Catalogue Module

/-- `PlanarRookMonoidAlgebras n S` is a free `S`-module, with the declared basis. -/
local instance instFree (n : ℕ) (S : Type*) [Field S] : Module.Free S (PlanarRookMonoidAlgebras n S) :=
  Module.Free.of_basis (Catalogue.PlanarRookMonoidAlgebras.basis n S)

/-- `PlanarRookMonoidAlgebras n S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (n : ℕ) (S : Type*) [Field S] : Module.Finite S (PlanarRookMonoidAlgebras n S) :=
  Module.Finite.of_basis (Catalogue.PlanarRookMonoidAlgebras.basis n S)

/-- Over every field `F`, the commutator `x y - y x` of the planar rook monoid algebra `F[𝒫_n]` has
tensor rank at most `((n + 1) ^ n)²`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (planarRookMonoidCommutator n F) ≤ ((n + 1) ^ n) * ((n + 1) ^ n) := by
  have h := bilinearRank_le_finrank_mul_finrank (planarRookMonoidCommutator n F)
  rw [finrank_eq_of_basis (Catalogue.PlanarRookMonoidAlgebras.basis n F)] at h
  have hl : (PlanarRookMonoidAlgebras.monoid n).elems.length ≤ (n + 1) ^ n := by
    show ((words (List.range (n + 1)) n).filter _).length ≤ _
    exact (List.length_filter_le _ _).trans (by rw [length_words, List.length_range])
  exact h.trans (Nat.mul_le_mul hl hl)

end PlanarRookMonoidAlgebras.R008119
