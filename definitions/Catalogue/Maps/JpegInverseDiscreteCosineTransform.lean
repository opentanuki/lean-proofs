import Catalogue.Maps.JpegForwardDiscreteCosineTransform

/-! The JPEG inverse discrete cosine transform: M001272 (JPEG inverse discrete cosine transform).

The coefficients `F(u, v)` with `0 ≤ u, v ≤ 7` form a vector of length 64 in row-major order, the
coefficient `F(u, v)` at the index `8u + v` given by `finProdFinEquiv`, and the samples `f(x, y)`
are listed in the same order of `(x, y)`. With the normalization `C` of the forward transform, the
samples are
`f(x, y) := (1/4) ∑ u, ∑ v, C(u) C(v) F(u, v) cos((2x + 1)uπ/16) cos((2y + 1)vπ/16)`. -/

namespace Catalogue

/-- The JPEG inverse discrete cosine transform of an `8 × 8` block over the real numbers:
`f(x, y) := (1/4) ∑ u, ∑ v, C(u) C(v) F(u, v) cos((2x + 1)uπ/16) cos((2y + 1)vπ/16)`, with
coefficients and samples in row-major order. -/
noncomputable def jpegInverseDiscreteCosineTransform : (Fin 64 → ℝ) →ₗ[ℝ] (Fin 64 → ℝ) :=
  (Matrix.of fun o i : Fin 64 =>
    let x := (finProdFinEquiv.symm o : Fin 8 × Fin 8).1
    let y := (finProdFinEquiv.symm o : Fin 8 × Fin 8).2
    let u := (finProdFinEquiv.symm i : Fin 8 × Fin 8).1
    let v := (finProdFinEquiv.symm i : Fin 8 × Fin 8).2
    1 / 4 * jpegScale u * jpegScale v * Real.cos (((2 * x + 1) * u : ℕ) * Real.pi / 16) *
      Real.cos (((2 * y + 1) * v : ℕ) * Real.pi / 16)).mulVecLin

end Catalogue
