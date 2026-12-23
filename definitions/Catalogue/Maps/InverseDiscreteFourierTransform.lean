import Catalogue.CyclicGroupAlgebras

/-! The inverse discrete Fourier transform: M001252 (Inverse discrete Fourier transform).

For a principal `n`-th root of unity `ω` in a commutative ring `R` in which `n` is a unit, the
inverse transform sends `X ∈ R^n` to the element `x = ∑ j < n, x_j e_j` of `R[C_n]` with
`x_j := n⁻¹ ∑ k < n, ω^{-jk} X_k`. Since `ω^n = 1`, `ω` is a unit, and `ω^{-jk}` is written as
`(ω⁻¹)^{jk}` with `ω⁻¹ = Ring.inverse ω`. -/

namespace Catalogue

open OpenTanuki Module

/-- The inverse discrete Fourier transform of length `n` for a principal `n`-th root of unity `ω`
in a commutative ring `R` in which `n` is invertible: `X ↦ x` with
`x_j := n⁻¹ ∑ k < n, ω^{-jk} X_k`, an element of `R[C_n]`. -/
noncomputable def inverseDiscreteFourierTransform (n : ℕ) (R : Type*) [CommRing R]
    [Invertible (n : R)] (ω : R) (_hω : IsPrincipalRoot ω n) :
    (Fin n → R) →ₗ[R] CyclicGroupAlgebras n R :=
  (CyclicGroupAlgebras.basis n R).equivFun.symm.toLinearMap ∘ₗ
    (Matrix.of fun j k : Fin n => ⅟(n : R) * Ring.inverse ω ^ ((j : ℕ) * k)).mulVecLin

end Catalogue
