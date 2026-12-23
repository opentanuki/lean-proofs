import Catalogue.JordanSpinFactors

/-! The trace of the Jordan spin factors: M001557 (Jordan spin factor trace). -/

namespace Catalogue

open OpenTanuki Module

/-- The trace `tr(x) := 2 x_0` of `x = (x_0, x̄)` in the spin factor `J(F^m)`, the coefficient of
`-λ` in the generic minimal polynomial `λ^2 - 2 x_0 λ + x_0^2 - x̄ · x̄`, as a vector with one
coordinate. The record assumes that the characteristic of `F` is not `2`; the definition is stated
over every field and agrees with the record under that condition. -/
noncomputable def jordanSpinFactorTrace (m : ℕ) (F : Type*) [Field F] :
    JordanSpinFactors m F →ₗ[F] (Fin 1 → F) where
  toFun x := fun _ => 2 * x 0
  map_add' x y := funext fun _ => by simp only [StructAlg.add_apply, Pi.add_apply, mul_add]
  map_smul' c x := funext fun _ => by
    simp only [StructAlg.smul_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Catalogue
