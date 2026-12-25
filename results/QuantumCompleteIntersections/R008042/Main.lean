import OpenTanuki.Algebra.NaiveBounds
import Catalogue.QuantumCompleteIntersections

/-! Over every field `K`, the commutator `x y - y x` of `K⟨x, y⟩/(xⁿ, yⁿ, yx - q xy)` has tensor
rank at most `n⁴`: one product for each pair of basis elements of the algebra, which has dimension
`n²`. -/

namespace QuantumCompleteIntersections.R008042

open OpenTanuki Catalogue Module

/-- Over every field `K`, the commutator `x y - y x` of `K⟨x, y⟩/(xⁿ, yⁿ, yx - q xy)` has tensor
rank at most `n⁴`. -/
theorem main (n : ℕ) (K : Type*) [Field K] (q : K) :
    bilinearRank (quantumCompleteIntersectionCommutator n K q) ≤ (n * n) * (n * n) := by
  have h := bilinearRank_le_finrank_mul_finrank (quantumCompleteIntersectionCommutator n K q)
  rw [finrank_eq_of_basis (Catalogue.QuantumCompleteIntersections.basis n K q)] at h
  exact h

end QuantumCompleteIntersections.R008042
