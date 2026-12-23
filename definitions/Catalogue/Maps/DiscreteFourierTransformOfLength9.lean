import Catalogue.CyclicGroupAlgebras
import Catalogue.Support.GroupsTransforms

/-! The complex discrete Fourier transform of length 9: M001259 (Discrete Fourier transform of length
9). It is the discrete Fourier transform of M001251 on `ℂ[C_9]` for the root `ω := e^{-2πi/9}`. -/

namespace Catalogue

/-- `e^{-2πi/9}` is a principal 9-th root of unity. -/
theorem isPrincipalRoot_exp_neg_9 :
    IsPrincipalRoot (Complex.exp (-2 * Real.pi * Complex.I / 9)) 9 := by
  simpa using isPrincipalRoot_exp_neg 9 (by norm_num)

/-- The complex discrete Fourier transform of length 9, with `ω := e^{-2πi/9}`:
`x̂_k := ∑ j < 9, ω^{jk} x_j` for `0 ≤ k < 9`. -/
noncomputable def discreteFourierTransformOfLength9 : CyclicGroupAlgebras 9 ℂ →ₗ[ℂ] (Fin 9 → ℂ) :=
  discreteFourierTransform 9 ℂ (Complex.exp (-2 * Real.pi * Complex.I / 9)) isPrincipalRoot_exp_neg_9

end Catalogue
