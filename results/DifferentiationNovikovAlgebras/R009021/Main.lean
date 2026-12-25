import OpenTanuki.Algebra.NaiveBounds
import Catalogue.DifferentiationNovikovAlgebras

/-! Over every field `F` of prime characteristic `p`, the product `f ∘ g := f g'` of the
differentiation Novikov algebra on `F[x]/(x^p)` has tensor rank at most `p²`: expanding both factors in the
basis `1, x, …, x^(p - 1)` writes the product with one multiplication for each pair of basis elements. -/

namespace DifferentiationNovikovAlgebras.R009021

open OpenTanuki Catalogue Module

/-- Over every field `F` of prime characteristic `p`, the product of the
differentiation Novikov algebra on `F[x]/(x^p)` has tensor rank at most `p²`. -/
theorem main (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    bilinearRank (differentiationNovikovProduct p F) ≤ p ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := DifferentiationNovikovAlgebras p F)
  rw [finrank_eq_of_basis (DifferentiationNovikovAlgebras.basis p F), ← pow_two] at h
  exact h

end DifferentiationNovikovAlgebras.R009021
