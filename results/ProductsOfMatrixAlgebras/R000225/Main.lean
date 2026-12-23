import OpenTanuki.Catalogue.SimultaneousProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, for every n ≥ 2, 150 independent products of n^4 × n^4 matrices have
tensor rank at least 300n^8 - 150, the Alder–Strassen bound for a product of 150 matrix algebras. -/

namespace ProductsOfMatrixAlgebras.R000225

open OpenTanuki

/-- Over the complex numbers, for every `n ≥ 2`, the simultaneous product of 150 pairs of `n^4 ×
n^4` matrices has rank at least `300 n^8 - 150`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) :
    300 * n ^ 8 - 150 ≤ tensorRank (Tensor.simMatMul ℂ 150 (n ^ 4)) := by
  have h := le_tensorRank_simMatMul ℂ 150 (n ^ 4) (Nat.one_le_pow _ _ (by omega))
  have e : (n ^ 4) ^ 2 = n ^ 8 := by ring
  have h1 : 1 ≤ n ^ 8 := Nat.one_le_pow _ _ (by omega)
  rw [e] at h
  generalize n ^ 8 = N at h h1 ⊢
  omega

end ProductsOfMatrixAlgebras.R000225
