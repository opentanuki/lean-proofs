import Catalogue.TemperleyLiebAlgebras

/-! The Temperley-Lieb algebra commutator, M000801, on the algebra `TL_n(δ)` of
`Catalogue.TemperleyLiebAlgebras`. -/

namespace Catalogue

open OpenTanuki Module

/-- The commutator of `TL_n(δ)`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def temperleyLiebCommutator (n : ℕ) (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras n F δ →ₗ[F] TemperleyLiebAlgebras n F δ →ₗ[F]
      TemperleyLiebAlgebras n F δ :=
  LinearMap.mul F (TemperleyLiebAlgebras n F δ) -
    (LinearMap.mul F (TemperleyLiebAlgebras n F δ)).flip

end Catalogue
