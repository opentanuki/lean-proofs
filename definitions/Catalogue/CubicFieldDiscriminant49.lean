import Catalogue.Basic

/-! The cubic field of discriminant `49`: O000964 (Cubic field of discriminant 49), the number
field with LMFDB label 3.3.49.1, which is the maximal real subfield of `ℚ(ζ_7)`.

The field is Mathlib's `AdjoinRoot (x^3 - x^2 - 2x + 1)` over `ℚ`, with the power basis
`1, θ, θ^2`. -/

namespace Catalogue

open Module Polynomial

/-- The cubic field of discriminant `49`, the quotient `ℚ[x]/(x^3 - x^2 - 2x + 1)`. -/
abbrev CubicFieldDiscriminant49 : Type :=
  AdjoinRoot (X ^ 3 - X ^ 2 - 2 * X + 1 : Polynomial ℚ)

/-- The power basis `1, θ, θ^2` of the cubic field of discriminant `49`, where
`θ^3 = θ^2 + 2θ - 1`. -/
noncomputable def CubicFieldDiscriminant49.basis : Basis (Fin 3) ℚ CubicFieldDiscriminant49 :=
  monicQuotientBasis (X ^ 3 - X ^ 2 - 2 * X + 1 : Polynomial ℚ) 3 (by compute_degree!)
    (by simp [coeff_X_pow, coeff_one, coeff_X])

end Catalogue
