import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! M001269 (Discrete sine transform III), a real linear map on sequences `x_0, …, x_{n-1}`. For `0 ≤ k < n`, the coefficient `X_k` samples the sines of frequencies `1, …, n` at the
midpoint `k + 1/2`, with the last term halved:
`X_k := (-1)^k x_{n-1}/2 + ∑ j = 0, …, n - 2, x_j sin((π/n)(j + 1)(k + 1/2))`. The halved last term
is the entry `(-1)^k/2` of the matrix in column `j = n - 1`.
Sequences are vectors `Fin n → ℝ`. -/

namespace Catalogue

/-- The type-III discrete sine transform of length `n` over the real numbers:
`X_k := (-1)^k x_{n-1}/2 + ∑ j = 0, …, n - 2, x_j sin((π/n)(j + 1)(k + 1/2))` for `0 ≤ k < n`,
whose matrix has the entry `(-1)^k/2` in column `n - 1` and `sin((π/n)(j + 1)(k + 1/2))` in
column `j ≤ n - 2`. The definition also accepts `n = 0`, which the record excludes, and agrees with
the record for `n ≥ 1`. -/
noncomputable def discreteSineTransformIII (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (Matrix.of fun k j : Fin n => if (j : ℕ) = n - 1 then (-1) ^ (k : ℕ) / 2
    else Real.sin (Real.pi / n * ((j : ℝ) + 1) * ((k : ℝ) + 1 / 2))).mulVecLin

end Catalogue
