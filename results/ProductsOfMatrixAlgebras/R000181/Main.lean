import OpenTanuki.Catalogue.SimultaneousProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, for every n ≥ 2, 10 independent products of n^2 × n^2 matrices have
tensor rank at least 20n^4 - 10, the Alder–Strassen bound for a product of 10 matrix algebras. -/

namespace ProductsOfMatrixAlgebras.R000181

open OpenTanuki

/-- Over the complex numbers, for every `n ≥ 2`, the simultaneous product of 10 pairs of `n^2 × n^2`
matrices has rank at least `20 n^4 - 10`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) :
    20 * n ^ 4 - 10 ≤ tensorRank (Tensor.simMatMul ℂ 10 (n ^ 2)) := by
  have h := le_tensorRank_simMatMul ℂ 10 (n ^ 2) (Nat.one_le_pow _ _ (by omega))
  have e : (n ^ 2) ^ 2 = n ^ 4 := by ring
  have h1 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
  rw [e] at h
  generalize n ^ 4 = N at h h1 ⊢
  omega

end ProductsOfMatrixAlgebras.R000181
