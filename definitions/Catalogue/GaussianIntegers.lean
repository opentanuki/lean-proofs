import Catalogue.ComplexNumbers

/-! The Gaussian integers: O000959 (Gaussian integers).

The ring `ℤ[i]` is the algebra of complex numbers over the integers, `Catalogue.ComplexNumbers ℤ`,
the quotient `ℤ[x]/(x^2 + 1)` with basis `1, i`. Its multiplication, squaring, conjugation, and
norm are those of the complex numbers over `ℤ`. -/

namespace Catalogue

open Module

/-- The Gaussian integers `ℤ[i] := ℤ[x]/(x^2 + 1)`, the complex numbers over `ℤ`. -/
abbrev GaussianIntegers : Type :=
  ComplexNumbers ℤ

/-- The basis `1, i` of the Gaussian integers. -/
noncomputable def GaussianIntegers.basis : Basis (Fin 2) ℤ GaussianIntegers :=
  ComplexNumbers.basis ℤ

end Catalogue
