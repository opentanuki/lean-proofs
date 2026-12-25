import OpenTanuki.Algebra.NaiveBounds
import Catalogue.FiniteSemifields

/-! For a prime `p` and a finite semifield of order `p^N`, given by its structure tensor
over the field with `p` elements, multiplication has tensor rank at most `N²`: expanding both factors in the
basis of size `N` writes the product with one multiplication for each pair of basis elements. -/

namespace FiniteSemifields.R009029

open OpenTanuki Catalogue Module

/-- For a prime `p` and a structure tensor `T` of a semifield of order `p^N`,
multiplication in the semifield has tensor rank at most `N²` over the field with `p` elements. -/
theorem main (p N : ℕ) [Fact p.Prime] (T : Tensor N N N (ZMod p)) (hT : IsSemifieldTensor p N T) :
    bilinearRank (finiteSemifieldMultiplication p N T hT) ≤ N ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := ZMod p) (A := FiniteSemifields p N T hT)
  rw [finrank_eq_of_basis (FiniteSemifields.basis p N T hT), ← pow_two] at h
  exact h

end FiniteSemifields.R009029
