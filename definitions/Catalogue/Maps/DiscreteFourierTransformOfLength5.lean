import Catalogue.CyclicGroupAlgebras
import Catalogue.Support.GroupsTransforms

/-! The complex discrete Fourier transform of length 5: M001256 (Discrete Fourier transform of length
5). It is the discrete Fourier transform of M001251 on `ℂ[C_5]` for the root `ω := e^{-2πi/5}`. -/

namespace Catalogue

/-- `e^{-2πi/5}` is a principal 5-th root of unity. -/
theorem isPrincipalRoot_exp_neg_5 :
    IsPrincipalRoot (Complex.exp (-2 * Real.pi * Complex.I / 5)) 5 := by
  simpa using isPrincipalRoot_exp_neg 5 (by norm_num)

/-- The complex discrete Fourier transform of length 5, with `ω := e^{-2πi/5}`:
`x̂_k := ∑ j < 5, ω^{jk} x_j` for `0 ≤ k < 5`. -/
noncomputable def discreteFourierTransformOfLength5 : CyclicGroupAlgebras 5 ℂ →ₗ[ℂ] (Fin 5 → ℂ) :=
  discreteFourierTransform 5 ℂ (Complex.exp (-2 * Real.pi * Complex.I / 5)) isPrincipalRoot_exp_neg_5

end Catalogue
