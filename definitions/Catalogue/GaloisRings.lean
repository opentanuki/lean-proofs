import Catalogue.Basic

/-! The Galois rings and their Frobenius map: O000953 (Galois rings) and M003107 (Galois ring
Frobenius map).

The ring `GR(p^k, r)` is Mathlib's `AdjoinRoot f` over `R = ZMod (p^k)`, with the basis
`1, x, …, x^(r - 1)` for a monic `f` of degree `r`, given by `f.degree ≤ r` and `f.coeff r = 1`.
The record asks that the reduction of `f` modulo `p` be irreducible, and for the Frobenius map
that `f` divide `x^(p^r - 1) - 1`; the definitions do not use these conditions. Its
multiplication, squaring, norm, and trace are those of `Catalogue.UnivariatePolynomialQuotients`
over `R`. -/

namespace Catalogue

open Module

/-- The Galois ring `GR(p^k, r)`, the quotient `R[x]/(f)` over `R = ZMod (p^k)`, which is the
Galois ring of characteristic `p^k` and rank `r` when `f` is monic of degree `r` with irreducible
reduction modulo `p`. -/
abbrev GaloisRings (p k : ℕ) (f : Polynomial (ZMod (p ^ k))) : Type :=
  AdjoinRoot f

/-- The basis `1, x, …, x^(r - 1)` of `GR(p^k, r)` over `ZMod (p^k)`, for a monic `f` of degree
`r`, given by `f.degree ≤ r` and `f.coeff r = 1`. -/
noncomputable def GaloisRings.basis (p k r : ℕ) (f : Polynomial (ZMod (p ^ k)))
    (hdeg : f.degree ≤ r) (hcoeff : f.coeff r = 1) :
    Basis (Fin r) (ZMod (p ^ k)) (GaloisRings p k f) :=
  monicQuotientBasis f r hdeg hcoeff

/-- The Galois ring Frobenius map `σ`, the `ZMod (p^k)`-linear map that sends each basis element
`x^i` to `x^(p i)`, reduced modulo `f`; when `f` divides `x^(p^r - 1) - 1` it is the Frobenius
automorphism of `GR(p^k, r)`. -/
noncomputable def galoisRingFrobenius (p k r : ℕ) (f : Polynomial (ZMod (p ^ k)))
    (hdeg : f.degree ≤ r) (hcoeff : f.coeff r = 1) :
    GaloisRings p k f →ₗ[ZMod (p ^ k)] GaloisRings p k f :=
  (GaloisRings.basis p k r f hdeg hcoeff).constr (ZMod (p ^ k))
    fun i => AdjoinRoot.root f ^ (p * (i : ℕ))

end Catalogue
