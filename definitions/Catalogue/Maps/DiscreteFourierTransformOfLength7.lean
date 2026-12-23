import Catalogue.CyclicGroupAlgebras
import Catalogue.Support.GroupsTransforms

/-! The complex discrete Fourier transform of length 7: M001257 (Discrete Fourier transform of length
7). It is the discrete Fourier transform of M001251 on `ℂ[C_7]` for the root `ω := e^{-2πi/7}`. -/

namespace Catalogue

/-- `e^{-2πi/7}` is a principal 7-th root of unity. -/
theorem isPrincipalRoot_exp_neg_7 :
    IsPrincipalRoot (Complex.exp (-2 * Real.pi * Complex.I / 7)) 7 := by
  simpa using isPrincipalRoot_exp_neg 7 (by norm_num)

/-- The complex discrete Fourier transform of length 7, with `ω := e^{-2πi/7}`:
`x̂_k := ∑ j < 7, ω^{jk} x_j` for `0 ≤ k < 7`. -/
noncomputable def discreteFourierTransformOfLength7 : CyclicGroupAlgebras 7 ℂ →ₗ[ℂ] (Fin 7 → ℂ) :=
  discreteFourierTransform 7 ℂ (Complex.exp (-2 * Real.pi * Complex.I / 7)) isPrincipalRoot_exp_neg_7

end Catalogue
