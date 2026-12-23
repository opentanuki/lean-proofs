import Catalogue.JordanSpinFactors
import Catalogue.Support.JordanNonassociative

/-! The Jordan triple product of the Jordan spin factors: M000737 (Jordan spin factor triple
product). -/

namespace Catalogue

open OpenTanuki Module

/-- The Jordan triple product `{x, y, z} := (x ∘ y) ∘ z + x ∘ (y ∘ z) - (x ∘ z) ∘ y` of the spin
factor `J(F^m)`, a trilinear map. The record assumes that the characteristic of `F` is not `2`;
the definition is stated over every field and agrees with the record under that condition. -/
noncomputable def jordanSpinFactorTripleProduct (m : ℕ) (F : Type*) [Field F] :
    JordanSpinFactors m F →ₗ[F] JordanSpinFactors m F →ₗ[F] JordanSpinFactors m F →ₗ[F]
      JordanSpinFactors m F :=
  jordanTripleMap F (JordanSpinFactors m F)

end Catalogue
