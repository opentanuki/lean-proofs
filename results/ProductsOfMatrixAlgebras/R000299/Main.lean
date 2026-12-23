import OpenTanuki.Catalogue.SimultaneousProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, for every n ≥ 2, 8 independent products of n^2 × n^2 matrices have
tensor rank at least 16n^4 - 8, the Alder–Strassen bound for a product of 8 matrix algebras. -/

namespace ProductsOfMatrixAlgebras.R000299

open OpenTanuki

/-- Over the complex numbers, for every `n ≥ 2`, the simultaneous product of 8 pairs of `n^2 × n^2`
matrices has rank at least `16 n^4 - 8`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) :
    16 * n ^ 4 - 8 ≤ tensorRank (Tensor.simMatMul ℂ 8 (n ^ 2)) := by
  have h := le_tensorRank_simMatMul ℂ 8 (n ^ 2) (Nat.one_le_pow _ _ (by omega))
  have e : (n ^ 2) ^ 2 = n ^ 4 := by ring
  have h1 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
  rw [e] at h
  generalize n ^ 4 = N at h h1 ⊢
  omega

end ProductsOfMatrixAlgebras.R000299
