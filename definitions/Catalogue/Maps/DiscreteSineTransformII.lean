import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! M001268 (Discrete sine transform II), a real linear map on sequences `x_0, …, x_{n-1}`. For `0 ≤ k < n`, the coefficient `X_k` samples a sine of frequency `k + 1` at the midpoints
`j + 1/2`: `X_k := ∑ j < n, x_j sin((π/n)(j + 1/2)(k + 1))`.
Sequences are vectors `Fin n → ℝ`. -/

namespace Catalogue

/-- The type-II discrete sine transform of length `n` over the real numbers:
`X_k := ∑ j < n, x_j sin((π/n)(j + 1/2)(k + 1))` for `0 ≤ k < n`. The definition also accepts
`n = 0`, which the record excludes, and agrees with the record for `n ≥ 1`. -/
noncomputable def discreteSineTransformII (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (Matrix.of fun k j : Fin n =>
    Real.sin (Real.pi / n * ((j : ℝ) + 1 / 2) * ((k : ℝ) + 1))).mulVecLin

end Catalogue
