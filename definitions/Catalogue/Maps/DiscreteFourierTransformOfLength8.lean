import Catalogue.CyclicGroupAlgebras
import Catalogue.Support.GroupsTransforms

/-! The complex discrete Fourier transform of length 8: M001258 (Discrete Fourier transform of length
8). It is the discrete Fourier transform of M001251 on `ℂ[C_8]` for the root `ω := e^{-2πi/8}`. -/

namespace Catalogue

/-- `e^{-2πi/8}` is a principal 8-th root of unity. -/
theorem isPrincipalRoot_exp_neg_8 :
    IsPrincipalRoot (Complex.exp (-2 * Real.pi * Complex.I / 8)) 8 := by
  simpa using isPrincipalRoot_exp_neg 8 (by norm_num)

/-- The complex discrete Fourier transform of length 8, with `ω := e^{-2πi/8}`:
`x̂_k := ∑ j < 8, ω^{jk} x_j` for `0 ≤ k < 8`. -/
noncomputable def discreteFourierTransformOfLength8 : CyclicGroupAlgebras 8 ℂ →ₗ[ℂ] (Fin 8 → ℂ) :=
  discreteFourierTransform 8 ℂ (Complex.exp (-2 * Real.pi * Complex.I / 8)) isPrincipalRoot_exp_neg_8

end Catalogue
