import Catalogue.Basic

/-! The number fields: O000962 (Number fields).

A number field of degree `n` is Mathlib's `AdjoinRoot f` over `ℚ`, with the power basis
`1, θ, …, θ^(n - 1)` for a monic `f` of degree `n`, given by `f.degree ≤ n` and `f.coeff n = 1`.
The record asks for an irreducible `f`, which makes the quotient a field; the definitions do not
use irreducibility. Its multiplication, squaring, inverse, norm, and trace are those of
`Catalogue.UnivariatePolynomialQuotients` over `ℚ`. -/

namespace Catalogue

open Module

/-- The number field `ℚ(θ) := ℚ[x]/(f)`, a number field of degree `n` when `f` is monic irreducible
of degree `n`. -/
abbrev NumberFields (f : Polynomial ℚ) : Type :=
  AdjoinRoot f

/-- The power basis `1, θ, …, θ^(n - 1)` of `ℚ[x]/(f)` for a monic `f` of degree `n`, given by
`f.degree ≤ n` and `f.coeff n = 1`. -/
noncomputable def NumberFields.basis (n : ℕ) (f : Polynomial ℚ) (hdeg : f.degree ≤ n)
    (hcoeff : f.coeff n = 1) : Basis (Fin n) ℚ (NumberFields f) :=
  monicQuotientBasis f n hdeg hcoeff

end Catalogue
