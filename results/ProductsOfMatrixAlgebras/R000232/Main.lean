import OpenTanuki.Catalogue.SimultaneousProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, for every n ≥ 2, 28 independent products of n^3 × n^3 matrices have
tensor rank at least 56n^6 - 28, the Alder–Strassen bound for a product of 28 matrix algebras. -/

namespace ProductsOfMatrixAlgebras.R000232

open OpenTanuki

/-- Over the complex numbers, for every `n ≥ 2`, the simultaneous product of 28 pairs of `n^3 × n^3`
matrices has rank at least `56 n^6 - 28`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) :
    56 * n ^ 6 - 28 ≤ tensorRank (Tensor.simMatMul ℂ 28 (n ^ 3)) := by
  have h := le_tensorRank_simMatMul ℂ 28 (n ^ 3) (Nat.one_le_pow _ _ (by omega))
  have e : (n ^ 3) ^ 2 = n ^ 6 := by ring
  have h1 : 1 ≤ n ^ 6 := Nat.one_le_pow _ _ (by omega)
  rw [e] at h
  generalize n ^ 6 = N at h h1 ⊢
  omega

end ProductsOfMatrixAlgebras.R000232
