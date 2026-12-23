import Catalogue.Support.PolynomialCrypto

/-! The truncated polynomial algebras over field extensions and their maps: O000119 (Truncated
polynomial algebras over field extensions), M000319 (Truncated polynomial multiplication over field
extensions), M000677 (Truncated polynomial squaring over field extensions), and M000678 (Truncated
polynomial inverse over field extensions).

With `L := K[y]/(g)` for a polynomial `g` of degree `r` over a field `K`, the algebra is
`L[t]/(t^l)`, Mathlib's `AdjoinRoot (X ^ l)` over `AdjoinRoot g`, viewed over `K` with the basis
`y^a t^b`, ordered first by `b` and then by `a`, so that `y^a t^b` has index `r b + a`. The record
asks for `g` monic irreducible and separable of degree `r`, which makes `L` a field; the definitions
use only that `g` is monic of degree `r`, given by `g.degree ≤ r` and `g.coeff r = 1`. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The algebra `L[t]/(t^l)` over `L := K[y]/(g)`, viewed over `K`. -/
abbrev TruncatedPolynomialAlgebrasOverFieldExtensions (l : ℕ) (K : Type*) [Field K]
    (g : Polynomial K) : Type _ :=
  AdjoinRoot (Polynomial.X ^ l : Polynomial (AdjoinRoot g))

/-- The basis `1, t, …, t^(l-1)` of `L[t]/(t^l)` over `L`. -/
noncomputable def TruncatedPolynomialAlgebrasOverFieldExtensions.basisOverExtension (l : ℕ)
    (K : Type*) [Field K] (g : Polynomial K) :
    Basis (Fin l) (AdjoinRoot g) (TruncatedPolynomialAlgebrasOverFieldExtensions l K g) :=
  monicQuotientBasis _ l (Polynomial.degree_X_pow_le l) (Polynomial.coeff_X_pow_self l)

/-- The basis `y^a t^b` of `L[t]/(t^l)` over `K`, for `g` monic of degree `r`, in which `y^a t^b`
has index `r b + a`. -/
noncomputable def TruncatedPolynomialAlgebrasOverFieldExtensions.basis (r l : ℕ) (K : Type*)
    [Field K] (g : Polynomial K) (hdeg : g.degree ≤ r) (hcoeff : g.coeff r = 1) :
    Basis (Fin (l * r)) K (TruncatedPolynomialAlgebrasOverFieldExtensions l K g) :=
  towerBasis (monicQuotientBasis g r hdeg hcoeff)
    (TruncatedPolynomialAlgebrasOverFieldExtensions.basisOverExtension l K g)

/-- The element of index `r b + a` of the basis over `K` is `y^a t^b`. -/
theorem TruncatedPolynomialAlgebrasOverFieldExtensions.basis_apply (r l : ℕ) (K : Type*) [Field K]
    (g : Polynomial K) (hdeg : g.degree ≤ r) (hcoeff : g.coeff r = 1) (a : Fin r) (b : Fin l) :
    TruncatedPolynomialAlgebrasOverFieldExtensions.basis r l K g hdeg hcoeff
        (finProdFinEquiv (b, a)) =
      monicQuotientBasis g r hdeg hcoeff a •
        TruncatedPolynomialAlgebrasOverFieldExtensions.basisOverExtension l K g b :=
  towerBasis_apply _ _ a b

/-- Truncated polynomial multiplication over a field extension, the bilinear map `(u, v) ↦ uv`
over `K`, whose coefficients in `L` are `w_k := ∑ i ≤ k, u_i v_{k-i}`. -/
noncomputable def truncatedPolynomialMultiplicationOverFieldExtensions (l : ℕ) (K : Type*)
    [Field K] (g : Polynomial K) :
    TruncatedPolynomialAlgebrasOverFieldExtensions l K g →ₗ[K]
      TruncatedPolynomialAlgebrasOverFieldExtensions l K g →ₗ[K]
        TruncatedPolynomialAlgebrasOverFieldExtensions l K g :=
  LinearMap.mul K (TruncatedPolynomialAlgebrasOverFieldExtensions l K g)

/-- Truncated polynomial squaring over a field extension, `u ↦ u^2`: the coordinates of `u^2` in
the basis `y^a t^b` over `K` as polynomials in the coordinates of `u`. -/
noncomputable def truncatedPolynomialSquaringOverFieldExtensions (r l : ℕ) (K : Type*) [Field K]
    (g : Polynomial K) (hdeg : g.degree ≤ r) (hcoeff : g.coeff r = 1) :
    Fin (l * r) → MvPolynomial (Fin (l * r)) K :=
  diagonalPolynomial (TruncatedPolynomialAlgebrasOverFieldExtensions.basis r l K g hdeg hcoeff)
    (TruncatedPolynomialAlgebrasOverFieldExtensions.basis r l K g hdeg hcoeff)
    (LinearMap.mul K (TruncatedPolynomialAlgebrasOverFieldExtensions l K g))

/-- The truncated polynomial inverse over a field extension, as rational functions of the
coordinates of `u` over `K`: the coordinates of the inverse of the generic element,
`adj(M_u) e_0 / det(M_u)` with `M_u` the matrix of multiplication by `u`. When `g` is irreducible,
so that `L` is a field, and `u_0 ≠ 0`, this should be the inverse `v` of the record, with
`v_0 = u_0⁻¹` and `v_k = -u_0⁻¹ ∑ 1 ≤ i ≤ k, u_i v_{k-i}`; that agreement is not proved here,
and the tests check it at two points. -/
noncomputable def truncatedPolynomialInverseOverFieldExtensions (r l : ℕ) (K : Type*) [Field K]
    (g : Polynomial K) (hdeg : g.degree ≤ r) (hcoeff : g.coeff r = 1) :
    Fin (l * r) → StraightLine.Division.RatFun (l * r) K :=
  inverseRational (TruncatedPolynomialAlgebrasOverFieldExtensions.basis r l K g hdeg hcoeff)

end Catalogue
