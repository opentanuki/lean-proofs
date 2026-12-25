import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.FiniteSemifields

/-! For a prime `p` and a finite semifield of order `p^N`, given by its structure tensor
over the field with `p` elements, multiplication has tensor rank at least `2 N - 1`. A semifield
has no zero divisors, so left multiplication by a nonzero element is injective, and an algebra of
dimension `N` with this property has multiplication rank at least `2 N - 1` by de Groote's bound,
which needs no associativity. -/

namespace FiniteSemifields.R009028

open OpenTanuki Catalogue Module

/-- For a prime `p` and a structure tensor `T` of a semifield of order `p^N`,
multiplication in the semifield has tensor rank at least `2 N - 1` over the field with `p`
elements. -/
theorem main (p N : ℕ) [Fact p.Prime] (T : Tensor N N N (ZMod p)) (hT : IsSemifieldTensor p N T) :
    2 * N - 1 ≤ bilinearRank (finiteSemifieldMultiplication p N T hT) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hdiv := FiniteSemifields.isDivisionAlgebra hT hN
    have h := two_finrank_sub_one_le_algebraRank_of_injective (F := ZMod p)
      (A := FiniteSemifields p N T hT) fun a ha => (hdiv.2 a ha).1.injective
    rw [finrank_eq_of_basis (FiniteSemifields.basis p N T hT)] at h
    exact h

end FiniteSemifields.R009028
