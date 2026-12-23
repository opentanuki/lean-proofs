import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! M001265 (Discrete cosine transform III), a real linear map on sequences `x_0, …, x_{n-1}`. For `0 ≤ k < n`, the coefficient `X_k` samples the cosines of frequencies `0, …, n - 1` at the
midpoint `k + 1/2`, with the constant term halved:
`X_k := x_0/2 + ∑ j = 1, …, n - 1, x_j cos((π/n) j (k + 1/2))`. The halved constant term is the
entry `1/2` of the matrix in column `j = 0`.
Sequences are vectors `Fin n → ℝ`. -/

namespace Catalogue

/-- The type-III discrete cosine transform of length `n` over the real numbers:
`X_k := x_0/2 + ∑ j = 1, …, n - 1, x_j cos((π/n) j (k + 1/2))` for `0 ≤ k < n`, whose matrix has
the entry `1/2` in column `0` and `cos((π/n) j (k + 1/2))` in column `j ≥ 1`. The definition also
accepts `n = 0`, which the record excludes, and agrees with the record for `n ≥ 1`. -/
noncomputable def discreteCosineTransformIII (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (Matrix.of fun k j : Fin n =>
    if (j : ℕ) = 0 then 1 / 2 else Real.cos (Real.pi / n * j * ((k : ℝ) + 1 / 2))).mulVecLin

end Catalogue
