import OpenTanuki.Algebra.NaiveBounds
import Catalogue.PartialTransformationMonoidAlgebras

/-! Over every field `F`, the commutator `x y - y x` of the partial transformation monoid algebra
`F[PT_n]`, all partial maps or the order-preserving ones, has tensor rank at most `((n + 1) ^ n)²`.
The basis is indexed by the elements of the monoid, and the elements are partial maps of
`{1, …, n}`, written as words of length `n` in the letters `0, …, n`, so there are at most
`(n + 1)^n` of them; one product for each pair of basis elements suffices. -/

namespace PartialTransformationMonoidAlgebras.R008125

open OpenTanuki Catalogue Module

/-- `PartialTransformationMonoidAlgebras n ordered S` is a free `S`-module, with the declared basis. -/
local instance instFree (n : ℕ) (ordered : Bool) (S : Type*) [Field S] : Module.Free S (PartialTransformationMonoidAlgebras n ordered S) :=
  Module.Free.of_basis (Catalogue.PartialTransformationMonoidAlgebras.basis n ordered S)

/-- `PartialTransformationMonoidAlgebras n ordered S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (n : ℕ) (ordered : Bool) (S : Type*) [Field S] : Module.Finite S (PartialTransformationMonoidAlgebras n ordered S) :=
  Module.Finite.of_basis (Catalogue.PartialTransformationMonoidAlgebras.basis n ordered S)

/-- Over every field `F`, the commutator `x y - y x` of the partial transformation monoid algebra
`F[PT_n]`, all partial maps or the order-preserving ones, has tensor rank at most `((n + 1) ^ n)²`.
-/
theorem main (n : ℕ) (ordered : Bool) (F : Type*) [Field F] :
    bilinearRank (partialTransformationMonoidCommutator n ordered F) ≤
      ((n + 1) ^ n) * ((n + 1) ^ n) := by
  have h := bilinearRank_le_finrank_mul_finrank (partialTransformationMonoidCommutator n ordered F)
  rw [finrank_eq_of_basis (Catalogue.PartialTransformationMonoidAlgebras.basis n ordered F)] at h
  have hl : (PartialTransformationMonoidAlgebras.monoid n ordered).elems.length ≤ (n + 1) ^ n := by
    show ((words (List.range (n + 1)) n).filter _).length ≤ _
    exact (List.length_filter_le _ _).trans (by rw [length_words, List.length_range])
  exact h.trans (Nat.mul_le_mul hl hl)

end PartialTransformationMonoidAlgebras.R008125
