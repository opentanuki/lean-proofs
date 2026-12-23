import Catalogue.CyclicGroupAlgebras
import Catalogue.Support.GroupsTransforms

/-! The complex discrete Fourier transform of length 16: M001260 (Discrete Fourier transform of length
16). It is the discrete Fourier transform of M001251 on `ℂ[C_16]` for the root `ω := e^{-2πi/16}`. -/

namespace Catalogue

/-- `e^{-2πi/16}` is a principal 16-th root of unity. -/
theorem isPrincipalRoot_exp_neg_16 :
    IsPrincipalRoot (Complex.exp (-2 * Real.pi * Complex.I / 16)) 16 := by
  simpa using isPrincipalRoot_exp_neg 16 (by norm_num)

/-- The complex discrete Fourier transform of length 16, with `ω := e^{-2πi/16}`:
`x̂_k := ∑ j < 16, ω^{jk} x_j` for `0 ≤ k < 16`. -/
noncomputable def discreteFourierTransformOfLength16 : CyclicGroupAlgebras 16 ℂ →ₗ[ℂ] (Fin 16 → ℂ) :=
  discreteFourierTransform 16 ℂ (Complex.exp (-2 * Real.pi * Complex.I / 16)) isPrincipalRoot_exp_neg_16

end Catalogue
