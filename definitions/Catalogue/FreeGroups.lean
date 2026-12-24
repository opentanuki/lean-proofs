import Catalogue.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-! The free groups and their truncated group algebra product: O000882 (Free groups) and M002862
(Truncated free group algebra multiplication).

The free group `F_r` is Mathlib's `FreeGroup (Fin r)`. For the truncated product, a letter is an
element `c` of `Fin (2r)`, standing for `x_{i+1}` when `c = 2i` and for `x_{i+1}⁻¹` when
`c = 2i + 1`, so that the letters are ordered `x_1, x_1⁻¹, x_2, x_2⁻¹, …`, and the inverse letter
exchanges `2i` and `2i + 1`. The reduced words of length at most `a` are listed by length and then lexicographically
(`FreeGroups.ball`), and the product of two reduced words is their concatenation with adjacent
inverse letters cancelled (`FreeGroups.reduce`). -/

namespace Catalogue

open OpenTanuki

/-- The free group `F_r` on `r` generators. -/
abbrev FreeGroups (r : ℕ) : Type :=
  FreeGroup (Fin r)

namespace FreeGroups

/-- The inverse of a letter: `x_{i+1}` (the even letter `2i`) and `x_{i+1}⁻¹` (the odd letter
`2i + 1`) are exchanged. -/
def invLetter {r : ℕ} (c : Fin (2 * r)) : Fin (2 * r) :=
  if h : (c : ℕ) % 2 = 0 then ⟨c + 1, by have := c.isLt; omega⟩
  else ⟨c - 1, by have := c.isLt; omega⟩

/-- Appending a letter to a reduced word, cancelling it against the last letter when they are
inverse. Words are stored with their last letter first. -/
def push {r : ℕ} : List (Fin (2 * r)) → Fin (2 * r) → List (Fin (2 * r))
  | c' :: w, c => if c' = invLetter c then w else c :: c' :: w
  | [], c => [c]

/-- The reduced word of a word, cancelling adjacent inverse letters from left to right. -/
def reduce {r : ℕ} (w : List (Fin (2 * r))) : List (Fin (2 * r)) :=
  (w.foldl push []).reverse

/-- The reduced words of length exactly `k`, in lexicographic order. -/
def sphere (r : ℕ) : ℕ → List (List (Fin (2 * r)))
  | 0 => [[]]
  | k + 1 => (sphere r k).flatMap fun w =>
      (List.finRange (2 * r)).filterMap fun c =>
        if w.getLast? = some (invLetter c) then none else some (w ++ [c])

/-- The reduced words of length at most `a`, ordered by length and then lexicographically. -/
def ball (r a : ℕ) : List (List (Fin (2 * r))) :=
  (List.range (a + 1)).flatMap (sphere r)

/-- The structure tensor of the truncated product: the entry `(i, j, k)` is `1` when the reduced
product of the `i`-th word of length at most `a` and the `j`-th word of length at most `b` is the
`k`-th word of length at most `a + b`. -/
def truncatedTensor (R : Type*) [CommRing R] (r a b : ℕ) :
    Tensor (ball r a).length (ball r b).length (ball r (a + b)).length R :=
  fun i j k => if reduce ((ball r a).get i ++ (ball r b).get j) = (ball r (a + b)).get k then 1 else 0

end FreeGroups

/-- The product of the group algebra of `F_r` on the elements supported on the reduced words of
lengths at most `a` and at most `b`, with values in the span of the words of length at most `a + b`,
in the bases of reduced words ordered by length and then lexicographically. -/
def truncatedFreeGroupAlgebraMultiplication (r a b : ℕ) (R : Type*) [CommRing R] :
    (Fin (FreeGroups.ball r a).length → R) →ₗ[R] (Fin (FreeGroups.ball r b).length → R) →ₗ[R]
      (Fin (FreeGroups.ball r (a + b)).length → R) :=
  tensorBilin (FreeGroups.truncatedTensor R r a b)

end Catalogue
