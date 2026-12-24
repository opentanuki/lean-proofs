import Catalogue.FiniteFieldExtensions

/-! The finite fields as structures: O000952 (Finite fields).

The field with `q = p^r` elements is the finite field extension `K[y]/(g)` of its prime field
`K = ZMod p`, Mathlib's `AdjoinRoot g`, with the basis `1, y, …, y^(r - 1)` for a monic `g` of
degree `r`, given by `g.degree ≤ r` and `g.coeff r = 1`. The record asks for an irreducible `g`,
which makes the quotient the field with `p^r` elements; the definitions do not use irreducibility.
Its multiplication, squaring, Frobenius map, trace, norm, and inverse are those of
`Catalogue.FiniteFieldExtensions` over `K = ZMod p`. -/

namespace Catalogue

open Module

/-- The finite field `𝔽_q` with `q = p^r` elements, the quotient `K[y]/(g)` of the polynomial ring
over the prime field `K = ZMod p` by a polynomial `g`, which is the field with `p^r` elements when
`g` is monic irreducible of degree `r`. -/
abbrev FiniteFields (p : ℕ) [Fact p.Prime] (g : Polynomial (ZMod p)) : Type :=
  FiniteFieldExtensions (ZMod p) g

/-- The basis `1, y, …, y^(r - 1)` of `𝔽_q` over its prime field, for a monic `g` of degree `r`,
given by `g.degree ≤ r` and `g.coeff r = 1`. -/
noncomputable def FiniteFields.basis (p r : ℕ) [Fact p.Prime] (g : Polynomial (ZMod p))
    (hdeg : g.degree ≤ r) (hcoeff : g.coeff r = 1) : Basis (Fin r) (ZMod p) (FiniteFields p g) :=
  FiniteFieldExtensions.basis r (ZMod p) g hdeg hcoeff

end Catalogue
