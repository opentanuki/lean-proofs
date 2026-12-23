import Catalogue.JordanSpinFactors
import Catalogue.Support.JordanNonassociative

/-! The quadratic representation of the Jordan spin factors: M000736 (Jordan spin factor
quadratic representation). -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The quadratic representation `U_x y := 2x ∘ (x ∘ y) - x^2 ∘ y` of the spin factor `J(F^m)`,
with `x^2 := x ∘ x`: the coordinates of `U_x y` in the basis `(1, 0), (0, e_1), …, (0, e_m)` as
polynomials in the coordinates `X 0, …, X m` of `x` and `X (m + 1), …, X (2m + 1)` of `y`. The
record assumes that the characteristic of `F` is not `2`; the definition is stated over every
field and agrees with the record under that condition. -/
noncomputable def jordanSpinFactorQuadraticRepresentation (m : ℕ) (F : Type*) [Field F] :
    Fin (m + 1) → MvPolynomial (Fin (m + 1 + (m + 1))) F :=
  quadraticRepresentationPolynomial (JordanSpinFactors.basis m F)

end Catalogue
