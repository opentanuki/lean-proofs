import OpenTanuki.FieldTheory.MultiquadraticModel

/-! The quadratic fields and their conjugation: O000957 (Quadratic fields) and M003103 (Quadratic
field conjugation).

The field `ℚ(√d)` is the framework's exact model `MultiQuadModel ![d]` of the multiquadratic field
with one radicand, on the coordinates in the basis `1, √d`. The record asks for an integer `d` that
is not a square, which makes it a field; the definitions accept every integer `d`. Its
multiplication, squaring, inverse, norm, and trace are those of
`Catalogue.UnivariatePolynomialQuotients` for `x^2 - d` over `ℚ`. -/

namespace Catalogue

open OpenTanuki Module

/-- The quadratic field `ℚ(√d)`, the quotient `ℚ[x]/(x^2 - d)`, on the coordinates in the basis
`1, √d`. -/
abbrev QuadraticFields (d : ℤ) : Type :=
  OpenTanuki.FieldTheory.MultiQuadModel ![(d : ℚ)]

/-- The basis `1, √d` of `ℚ(√d)`. -/
noncomputable def QuadraticFields.basis (d : ℤ) : Basis (Fin 2) ℚ (QuadraticFields d) :=
  StructAlg.basis

/-- Quadratic field conjugation `a + b√d ↦ a - b√d`, the automorphism of `ℚ(√d)` that negates the
square root, as a linear map over `ℚ`. -/
def quadraticFieldConjugation (d : ℤ) : QuadraticFields d →ₗ[ℚ] QuadraticFields d :=
  (OpenTanuki.FieldTheory.MultiQuadModel.flipRoot ![(d : ℚ)] 0).toLinearMap

end Catalogue
