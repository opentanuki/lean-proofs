import Catalogue.MlDsaPolynomialRing

/-! The ML-DSA inverse number-theoretic transform: M001385 (ML-DSA inverse number-theoretic
transform). -/

namespace Catalogue

open Module

/-- The ML-DSA inverse number-theoretic transform `ŵ ↦ w`, with
`w_j := 256⁻¹ ∑ i < 256, ŵ_i r_i^(-j)` for `j < 256`, where `r_i := 1753^(2 BitRev_8(i) + 1)` and
`256⁻¹ = 8347681` in the field of integers modulo `8380417`: the matrix with entries
`256⁻¹ (r_i⁻¹)^j`, followed by the coefficients of the ring element. -/
noncomputable def mlDsaInverseNtt : (Fin 256 → ZMod 8380417) →ₗ[ZMod 8380417] MlDsaPolynomialRing :=
  MlDsaPolynomialRing.basis.equivFun.symm.toLinearMap ∘ₗ
    (Matrix.of fun j i : Fin 256 =>
      (256 : ZMod 8380417)⁻¹ * (MlDsaPolynomialRing.root i)⁻¹ ^ (j : ℕ)).mulVecLin

end Catalogue
