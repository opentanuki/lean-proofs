import Catalogue.CyclicGroupAlgebras
import Catalogue.Support.GroupsTransforms

/-! The complex discrete Fourier transform of length 4: M001255 (Discrete Fourier transform of length
4). It is the discrete Fourier transform of M001251 on `ℂ[C_4]` for the root `ω := e^{-2πi/4} = -i`. -/

namespace Catalogue

/-- `-i = e^{-2πi/4}` is a principal fourth root of unity. -/
theorem isPrincipalRoot_neg_I_four : IsPrincipalRoot (-Complex.I) 4 :=
  IsPrincipalRoot.of_isPrimitiveRoot (by simpa using Complex.isPrimitiveRoot_I.inv)

/-- The complex discrete Fourier transform of length 4, with `ω := e^{-2πi/4} = -i`:
`x̂_k := ∑ j < 4, (-i)^{jk} x_j` for `0 ≤ k < 4`. -/
noncomputable def discreteFourierTransformOfLength4 : CyclicGroupAlgebras 4 ℂ →ₗ[ℂ] (Fin 4 → ℂ) :=
  discreteFourierTransform 4 ℂ (-Complex.I) isPrincipalRoot_neg_I_four

end Catalogue
