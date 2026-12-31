import Catalogue.ComplexNumbers
import Catalogue.RankHelpers.QuadraticQuotients
import OpenTanuki.Algebra.Division
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Basic.Real.Basic
import Catalogue.RankHelpers.FiniteInstances

/-! Over the real numbers, complex multiplication has tensor rank `3`. The polynomial `i^2 + 1`
has no real root, so `ℝ[i]/(i^2 + 1)` is a field of dimension `2`, and de Groote's bound for
algebras without zero divisors gives `2 · 2 - 1 = 3`; Karatsuba's identity uses three products. -/

namespace ComplexNumbers.R010489
open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The polynomial `X^2 + 1` is irreducible over the real numbers. -/
theorem irreducible_sq_add_one : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℝ) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).natDegree = 2 := by compute_degree!
    rw [this]; decide
  · intro x hx
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hx
    nlinarith [sq_nonneg x]

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.complexMultiplication ℝ) = 3 := by
  have : Fact (Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℝ)) := ⟨irreducible_sq_add_one⟩
  apply le_antisymm
  · exact algebraRank_adjoinRoot_le_three _ (by compute_degree!) (by simp [Polynomial.coeff_one])
  · have h := two_finrank_sub_one_le_algebraRank ℝ (ComplexNumbers ℝ)
    rw [finrank_eq_of_basis (ComplexNumbers.basis ℝ)] at h
    exact h

end ComplexNumbers.R010489