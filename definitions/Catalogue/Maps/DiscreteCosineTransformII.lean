import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! M001264 (Discrete cosine transform II), a real linear map on sequences `x_0, …, x_{n-1}`. For `0 ≤ k < n`, the coefficient `X_k` samples a cosine of frequency `k` at the midpoints
`j + 1/2`: `X_k := ∑ j < n, x_j cos((π/n)(j + 1/2)k)`.
Sequences are vectors `Fin n → ℝ`. -/

namespace Catalogue

/-- The type-II discrete cosine transform of length `n` over the real numbers:
`X_k := ∑ j < n, x_j cos((π/n)(j + 1/2)k)` for `0 ≤ k < n`. The definition also accepts `n = 0`,
which the record excludes, and agrees with the record for `n ≥ 1`. -/
noncomputable def discreteCosineTransformII (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (Matrix.of fun k j : Fin n => Real.cos (Real.pi / n * ((j : ℝ) + 1 / 2) * k)).mulVecLin

end Catalogue
