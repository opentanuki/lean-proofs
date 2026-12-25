import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.QuantumCompleteIntersections

/-! Over every field `K`, multiplication in `K⟨x, y⟩/(xⁿ, yⁿ, yx - q xy)` has tensor rank at least
`2 n² - 1`. The algebra is local of dimension `n²`, so it has exactly one maximal two-sided ideal,
and the Alder-Strassen theorem bounds the rank by `2 n - 1` for an associative algebra of dimension
`n` with one maximal two-sided ideal. -/

namespace QuantumCompleteIntersections.R008040

open OpenTanuki Catalogue Module

/-- Over every field `K`, multiplication in `K⟨x, y⟩/(xⁿ, yⁿ, yx - q xy)` has tensor rank at least
`2 n² - 1`. -/
theorem main (n : ℕ) (K : Type*) [Field K] (q : K) (hn : 0 < n) :
    2 * (n * n) - 1 ≤ bilinearRank (quantumCompleteIntersectionMultiplication n K q) := by
  have : IsLocalRing (QuantumCompleteIntersections n K q) := Catalogue.QuantumCompleteIntersections.isLocal hn K q
  have h := algebraRank_alderStrassen_local K (QuantumCompleteIntersections n K q)
  rw [finrank_eq_of_basis (Catalogue.QuantumCompleteIntersections.basis n K q)] at h
  exact h

end QuantumCompleteIntersections.R008040
