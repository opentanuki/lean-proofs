import OpenTanuki.Algebra.NaiveBounds
import Catalogue.FiniteSemifields

/-! For a prime `p` and a finite semifield of order `p^N`, given by its structure tensor
over the field with `p` elements, the commutator `[x, y] := xy - yx` has tensor rank at most `N²`:
expanding both arguments in the standard basis writes it with one multiplication for each pair of
basis elements. -/

namespace FiniteSemifields.R009027

open OpenTanuki Catalogue Module

/-- For a prime `p` and a structure tensor `T` of a semifield of order `p^N`, the
commutator of the semifield has tensor rank at most `N²` over the field with `p` elements. -/
theorem main (p N : ℕ) [Fact p.Prime] (T : Tensor N N N (ZMod p)) (hT : IsSemifieldTensor p N T) :
    bilinearRank (finiteSemifieldCommutator p N T hT) ≤ N ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (finiteSemifieldCommutator p N T hT)
  rw [finrank_eq_of_basis (FiniteSemifields.basis p N T hT), ← pow_two] at h
  exact h

end FiniteSemifields.R009027
