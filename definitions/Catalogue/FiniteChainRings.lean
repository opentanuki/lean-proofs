import Catalogue.Support.PolynomialCrypto
import Catalogue.Support.NaturalMaps

/-! The finite chain rings and their maps: O000954 (Finite chain rings), M003108 (Finite chain ring
multiplication), M003109 (Finite chain ring squaring), M003110 (Finite chain ring norm),
M003111 (Finite chain ring trace), and M003123 (Finite chain ring addition).

With `S := R[y]/(f)` over `R = ZMod (p^k)`, the Galois ring `GR(p^k, r)` for a monic `f` of degree
`r`, the ring is `S[x]/(g)`, Mathlib's `AdjoinRoot g` over `AdjoinRoot f`, viewed over `R` with the
basis `y^a x^b`, ordered first by `b` and then by `a`, so that `y^a x^b` has index `r b + a`. The
record asks for `f` with irreducible reduction modulo `p` and for `g` Eisenstein of degree `e`; the
definitions use only that `f` and `g` are monic of degrees `r` and `e`, given by `f.degree ≤ r`,
`f.coeff r = 1`, `g.degree ≤ e`, and `g.coeff e = 1`. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The finite chain ring `S[x]/(g)` over the Galois ring `S = R[y]/(f)`, with `R = ZMod (p^k)`. -/
abbrev FiniteChainRings (p k : ℕ) (f : Polynomial (ZMod (p ^ k))) (g : Polynomial (AdjoinRoot f)) :
    Type :=
  AdjoinRoot g

/-- The basis `y^a x^b` of `S[x]/(g)` over `R = ZMod (p^k)`, in which `y^a x^b` has index `r b + a`,
for monic `f` and `g` of degrees `r` and `e`. -/
noncomputable def FiniteChainRings.basis (p k r e : ℕ) (f : Polynomial (ZMod (p ^ k)))
    (g : Polynomial (AdjoinRoot f)) (hfdeg : f.degree ≤ r) (hfcoeff : f.coeff r = 1)
    (hgdeg : g.degree ≤ e) (hgcoeff : g.coeff e = 1) :
    Basis (Fin (e * r)) (ZMod (p ^ k)) (FiniteChainRings p k f g) :=
  towerBasis (monicQuotientBasis f r hfdeg hfcoeff) (monicQuotientBasis g e hgdeg hgcoeff)

/-- The element of index `r b + a` of the basis is `y^a x^b`. -/
theorem FiniteChainRings.basis_apply (p k r e : ℕ) (f : Polynomial (ZMod (p ^ k)))
    (g : Polynomial (AdjoinRoot f)) (hfdeg : f.degree ≤ r) (hfcoeff : f.coeff r = 1)
    (hgdeg : g.degree ≤ e) (hgcoeff : g.coeff e = 1) (a : Fin r) (b : Fin e) :
    FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff (finProdFinEquiv (b, a)) =
      monicQuotientBasis f r hfdeg hfcoeff a • monicQuotientBasis g e hgdeg hgcoeff b :=
  towerBasis_apply _ _ a b

/-- Finite chain ring multiplication, the bilinear map `(u, v) ↦ uv` of `S[x]/(g)` over
`R = ZMod (p^k)`. -/
noncomputable def finiteChainRingMultiplication (p k : ℕ) (f : Polynomial (ZMod (p ^ k)))
    (g : Polynomial (AdjoinRoot f)) :
    FiniteChainRings p k f g →ₗ[ZMod (p ^ k)] FiniteChainRings p k f g →ₗ[ZMod (p ^ k)]
      FiniteChainRings p k f g :=
  LinearMap.mul (ZMod (p ^ k)) (FiniteChainRings p k f g)

/-- Finite chain ring squaring `u ↦ u^2 := uu`: the coordinates of `u^2` in the basis `y^a x^b`
as polynomials in the coordinates of `u`. -/
noncomputable def finiteChainRingSquaring (p k r e : ℕ) (f : Polynomial (ZMod (p ^ k)))
    (g : Polynomial (AdjoinRoot f)) (hfdeg : f.degree ≤ r) (hfcoeff : f.coeff r = 1)
    (hgdeg : g.degree ≤ e) (hgcoeff : g.coeff e = 1) :
    Fin (e * r) → MvPolynomial (Fin (e * r)) (ZMod (p ^ k)) :=
  diagonalPolynomial (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff)
    (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff)
    (LinearMap.mul (ZMod (p ^ k)) (FiniteChainRings p k f g))

/-- The finite chain ring norm `N(u) := det(M_u)`, where `M_u` is the matrix of multiplication by
`u` in the basis `y^a x^b`, as a polynomial in the coordinates of `u`. -/
noncomputable def finiteChainRingNorm (p k r e : ℕ) (f : Polynomial (ZMod (p ^ k)))
    (g : Polynomial (AdjoinRoot f)) (hfdeg : f.degree ≤ r) (hfcoeff : f.coeff r = 1)
    (hgdeg : g.degree ≤ e) (hgcoeff : g.coeff e = 1) :
    Fin 1 → MvPolynomial (Fin (e * r)) (ZMod (p ^ k)) :=
  normPolynomial (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff)

/-- The finite chain ring trace `Tr(u) := tr(M_u)`, where `M_u` is the matrix of multiplication by
`u` in the basis `y^a x^b`, as a linear map to `ZMod (p^k)`. -/
noncomputable def finiteChainRingTrace (p k r e : ℕ) (f : Polynomial (ZMod (p ^ k)))
    (g : Polynomial (AdjoinRoot f)) (hfdeg : f.degree ≤ r) (hfcoeff : f.coeff r = 1)
    (hgdeg : g.degree ≤ e) (hgcoeff : g.coeff e = 1) :
    FiniteChainRings p k f g →ₗ[ZMod (p ^ k)] (Fin 1 → ZMod (p ^ k)) :=
  traceForm (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff)

/-- Finite chain ring addition `(u, v) ↦ u + v`, coordinate by coordinate in the basis `y^a x^b`, in
the variables `u_0, …, u_(re-1), v_0, …, v_(re-1)`. -/
noncomputable def finiteChainRingAddition (p k r e : ℕ) (f : Polynomial (ZMod (p ^ k)))
    (g : Polynomial (AdjoinRoot f)) (hfdeg : f.degree ≤ r) (hfcoeff : f.coeff r = 1)
    (hgdeg : g.degree ≤ e) (hgcoeff : g.coeff e = 1) :
    Fin (e * r) → MvPolynomial (Fin (e * r + e * r)) (ZMod (p ^ k)) :=
  basisAddition (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff)

end Catalogue
