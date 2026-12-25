import OpenTanuki.Algebra.NaiveBounds
import Catalogue.QuantumCompleteIntersections

/-! Over every field `K`, multiplication in `K⟨x, y⟩/(xⁿ, yⁿ, yx - q xy)` has tensor rank at most
`n⁴`: one product for each pair of basis elements of the algebra, which has dimension `n²`. -/

namespace QuantumCompleteIntersections.R008041

open OpenTanuki Catalogue Module

/-- Over every field `K`, multiplication in `K⟨x, y⟩/(xⁿ, yⁿ, yx - q xy)` has tensor rank at most
`n⁴`. -/
theorem main (n : ℕ) (K : Type*) [Field K] (q : K) :
    bilinearRank (quantumCompleteIntersectionMultiplication n K q) ≤ (n * n) * (n * n) := by
  have h := algebraRank_le_finrank_mul_finrank (R := K) (A := QuantumCompleteIntersections n K q)
  rw [finrank_eq_of_basis (Catalogue.QuantumCompleteIntersections.basis n K q)] at h
  exact h

end QuantumCompleteIntersections.R008041
