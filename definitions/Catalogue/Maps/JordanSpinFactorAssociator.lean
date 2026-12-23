import Catalogue.JordanSpinFactors
import Catalogue.Support.JordanNonassociative

/-! The associator of the Jordan spin factors: M000735 (Jordan spin factor associator). -/

namespace Catalogue

open OpenTanuki Module

/-- The associator `(x, y, z) := (x ∘ y) ∘ z - x ∘ (y ∘ z)` of the spin factor `J(F^m)`, a
trilinear map. -/
noncomputable def jordanSpinFactorAssociator (m : ℕ) (F : Type*) [Field F] :
    JordanSpinFactors m F →ₗ[F] JordanSpinFactors m F →ₗ[F] JordanSpinFactors m F →ₗ[F]
      JordanSpinFactors m F :=
  associatorMap F (JordanSpinFactors m F)

end Catalogue
