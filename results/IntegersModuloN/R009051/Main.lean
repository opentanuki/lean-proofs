import OpenTanuki.Algebra.NaiveBounds
import Catalogue.IntegersModuloN

/-! For every `n ≥ 2`, modular multiplication `(a, b) ↦ a b mod n` has tensor rank at most
`1` over `ℤ/n`: the ring has the basis `1`, and the product is the single multiplication of the
two coordinates. -/

namespace IntegersModuloN.R009051

open OpenTanuki Catalogue Module

/-- For every `n ≥ 2`, multiplication in `ℤ/n` has tensor rank at most `1 · 1 = 1` over
`ℤ/n`. -/
theorem main (n : ℕ) [Fact (1 < n)] : bilinearRank (modularMultiplication n) ≤ 1 := by
  have h := algebraRank_le_finrank_mul_finrank (R := ZMod n) (A := IntegersModuloN n)
  rw [finrank_eq_of_basis (IntegersModuloN.basis n)] at h
  exact h

end IntegersModuloN.R009051
