import OpenTanuki.Algebra.NaiveBounds
import Catalogue.DifferentiationNovikovAlgebras

/-! Over every field `F` of prime characteristic `p`, the commutator
`[f, g] := f g' - g f'` of the differentiation Novikov algebra on `F[x]/(x^p)` has tensor rank at
most `p²`: expanding both arguments in the basis `1, x, …, x^(p - 1)` writes it with one
multiplication for each pair of basis elements. -/

namespace DifferentiationNovikovAlgebras.R009019

open OpenTanuki Catalogue Module

/-- Over every field `F` of prime characteristic `p`, the commutator of the
differentiation Novikov algebra on `F[x]/(x^p)` has tensor rank at most `p²`. -/
theorem main (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    bilinearRank (differentiationNovikovCommutator p F) ≤ p ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (differentiationNovikovCommutator p F)
  rw [finrank_eq_of_basis (DifferentiationNovikovAlgebras.basis p F), ← pow_two] at h
  exact h

end DifferentiationNovikovAlgebras.R009019
