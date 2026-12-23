import OpenTanuki.Catalogue.SimultaneousProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, for every n ≥ 2, 14 independent products of n^3 × n^3 matrices have
tensor rank at least 28n^6 - 14, the Alder–Strassen bound for a product of 14 matrix algebras. -/

namespace ProductsOfMatrixAlgebras.R000210

open OpenTanuki

/-- Over the complex numbers, for every `n ≥ 2`, the simultaneous product of 14 pairs of `n^3 × n^3`
matrices has rank at least `28 n^6 - 14`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) :
    28 * n ^ 6 - 14 ≤ tensorRank (Tensor.simMatMul ℂ 14 (n ^ 3)) := by
  have h := le_tensorRank_simMatMul ℂ 14 (n ^ 3) (Nat.one_le_pow _ _ (by omega))
  have e : (n ^ 3) ^ 2 = n ^ 6 := by ring
  have h1 : 1 ≤ n ^ 6 := Nat.one_le_pow _ _ (by omega)
  rw [e] at h
  generalize n ^ 6 = N at h h1 ⊢
  omega

end ProductsOfMatrixAlgebras.R000210
