import Catalogue.Basic
import Mathlib.NumberTheory.NumberField.Basic

/-! The extensions of number fields: O000965 (Extensions of number fields).

The extension `L := K[x]/(g)` of a number field `K` is Mathlib's `AdjoinRoot g`, with the power
basis `1, θ, …, θ^(m - 1)` over `K` for a monic `g` of degree `m`, given by `g.degree ≤ m` and
`g.coeff m = 1`. The record asks for an irreducible `g`, which makes `L` a field; the definitions
do not use irreducibility. Its multiplication, squaring, inverse, relative norm, and relative trace
are those of `Catalogue.UnivariatePolynomialQuotients` over `K`. -/

namespace Catalogue

open Module

/-- The extension `L := K[x]/(g)` of a number field `K`, of degree `m` when `g` is monic
irreducible of degree `m`. -/
abbrev NumberFieldExtensions (K : Type*) [Field K] [NumberField K] (g : Polynomial K) : Type _ :=
  AdjoinRoot g

/-- The power basis `1, θ, …, θ^(m - 1)` of `K[x]/(g)` over `K` for a monic `g` of degree `m`,
given by `g.degree ≤ m` and `g.coeff m = 1`. -/
noncomputable def NumberFieldExtensions.basis (m : ℕ) (K : Type*) [Field K] [NumberField K]
    (g : Polynomial K) (hdeg : g.degree ≤ m) (hcoeff : g.coeff m = 1) :
    Basis (Fin m) K (NumberFieldExtensions K g) :=
  monicQuotientBasis g m hdeg hcoeff

end Catalogue
