import Catalogue.MlKemPolynomialRing

/-! The ML-KEM inverse number-theoretic transform: M001381 (ML-KEM inverse number-theoretic
transform). -/

namespace Catalogue

open Module

/-- The ML-KEM inverse number-theoretic transform `f̂ ↦ f`, with
`f_{2j} := 128⁻¹ ∑ i < 128, f̂_{2i} γ_i^(-j)` and `f_{2j+1} := 128⁻¹ ∑ i < 128, f̂_{2i+1} γ_i^(-j)`
for `j < 128`, where `γ_i := 17^(2 BitRev_7(i) + 1)` and `128⁻¹ = 3303` in the field of integers
modulo `3329`: the matrix whose entry `(m, o)` is `128⁻¹ (γ_{⌊o/2⌋}⁻¹)^{⌊m/2⌋}` when `m` and `o`
have the same parity and `0` otherwise, followed by the coefficients of the ring element. -/
noncomputable def mlKemInverseNtt : (Fin 256 → ZMod 3329) →ₗ[ZMod 3329] MlKemPolynomialRing :=
  MlKemPolynomialRing.basis.equivFun.symm.toLinearMap ∘ₗ
    (Matrix.of fun m o : Fin 256 =>
      if (m : ℕ) % 2 = (o : ℕ) % 2 then
        (128 : ZMod 3329)⁻¹ * (MlKemPolynomialRing.gamma (o / 2))⁻¹ ^ ((m : ℕ) / 2)
      else 0).mulVecLin

end Catalogue
