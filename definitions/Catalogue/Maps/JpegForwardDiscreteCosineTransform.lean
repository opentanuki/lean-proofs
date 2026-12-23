import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic

/-! The JPEG forward discrete cosine transform: M001271 (JPEG forward discrete cosine transform).

An `8 × 8` block of samples `f(x, y)` with `0 ≤ x, y ≤ 7` is a vector of length 64 in row-major
order, the sample `f(x, y)` at the index `8x + y` given by `finProdFinEquiv`, and the coefficients
`F(u, v)` are listed in the same order of `(u, v)`. With `C(0) := 1/√2` and `C(u) := 1` for
`1 ≤ u ≤ 7`, the coefficients are
`F(u, v) := (1/4) C(u) C(v) ∑ x, ∑ y, f(x, y) cos((2x + 1)uπ/16) cos((2y + 1)vπ/16)`. -/

namespace Catalogue

/-- The normalization `C(0) := 1/√2` and `C(u) := 1` for `1 ≤ u ≤ 7` of the JPEG cosine
transforms. -/
noncomputable def jpegScale (u : Fin 8) : ℝ := if (u : ℕ) = 0 then 1 / Real.sqrt 2 else 1

/-- The JPEG forward discrete cosine transform of an `8 × 8` block over the real numbers:
`F(u, v) := (1/4) C(u) C(v) ∑ x, ∑ y, f(x, y) cos((2x + 1)uπ/16) cos((2y + 1)vπ/16)`, with
samples and coefficients in row-major order. -/
noncomputable def jpegForwardDiscreteCosineTransform : (Fin 64 → ℝ) →ₗ[ℝ] (Fin 64 → ℝ) :=
  (Matrix.of fun o i : Fin 64 =>
    let u := (finProdFinEquiv.symm o : Fin 8 × Fin 8).1
    let v := (finProdFinEquiv.symm o : Fin 8 × Fin 8).2
    let x := (finProdFinEquiv.symm i : Fin 8 × Fin 8).1
    let y := (finProdFinEquiv.symm i : Fin 8 × Fin 8).2
    1 / 4 * jpegScale u * jpegScale v * Real.cos (((2 * x + 1) * u : ℕ) * Real.pi / 16) *
      Real.cos (((2 * y + 1) * v : ℕ) * Real.pi / 16)).mulVecLin

end Catalogue
