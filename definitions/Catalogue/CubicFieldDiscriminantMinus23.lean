import Catalogue.Basic

/-! The cubic field of discriminant `-23`: O000963 (Cubic field of discriminant -23), the number
field with LMFDB label 3.1.23.1.

The field is Mathlib's `AdjoinRoot (x^3 - x^2 + 1)` over `ℚ`, with the power basis
`1, θ, θ^2`. -/

namespace Catalogue

open Module Polynomial

/-- The cubic field of discriminant `-23`, the quotient `ℚ[x]/(x^3 - x^2 + 1)`. -/
abbrev CubicFieldDiscriminantMinus23 : Type :=
  AdjoinRoot (X ^ 3 - X ^ 2 + 1 : Polynomial ℚ)

/-- The power basis `1, θ, θ^2` of the cubic field of discriminant `-23`, where `θ^3 = θ^2 - 1`. -/
noncomputable def CubicFieldDiscriminantMinus23.basis :
    Basis (Fin 3) ℚ CubicFieldDiscriminantMinus23 :=
  monicQuotientBasis (X ^ 3 - X ^ 2 + 1 : Polynomial ℚ) 3 (by compute_degree!)
    (by simp [coeff_X_pow, coeff_one])

end Catalogue
