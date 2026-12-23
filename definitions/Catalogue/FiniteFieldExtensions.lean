import Catalogue.Support.PolynomialCrypto
import Mathlib.FieldTheory.Finite.Basic

/-! The finite field extensions `K[y]/(g)` and their maps: O000118 (Finite field extensions),
M000318 (Finite field multiplication), M000672 (Finite field squaring), M000673 (Finite field
Frobenius map), M000674 (Finite field trace), M000675 (Finite field norm), and M000676 (Finite
field inverse).

The algebra is Mathlib's `AdjoinRoot g` over a finite field `K` with `q` elements, for a monic
polynomial `g` of degree `n`, given by `g.degree ≤ n` and `g.coeff n = 1`, with the basis
`1, y, …, y^(n - 1)`. The record asks for an irreducible `g`, which makes the algebra the field
with `q^n` elements; the definitions do not use irreducibility and agree with the record when
`g` is irreducible. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The finite field extension `K[y]/(g)` of a finite field `K` by a polynomial `g`, the field
with `q^n` elements when `g` is monic irreducible of degree `n` and `K` has `q` elements. -/
abbrev FiniteFieldExtensions (K : Type*) [Field K] [Fintype K] (g : Polynomial K) : Type _ :=
  AdjoinRoot g

/-- The basis `1, y, …, y^(n - 1)` of `K[y]/(g)` for a monic `g` of degree `n`, given by
`g.degree ≤ n` and `g.coeff n = 1`. -/
noncomputable def FiniteFieldExtensions.basis (n : ℕ) (K : Type*) [Field K] [Fintype K]
    (g : Polynomial K) (hdeg : g.degree ≤ n) (hcoeff : g.coeff n = 1) :
    Basis (Fin n) K (FiniteFieldExtensions K g) :=
  monicQuotientBasis g n hdeg hcoeff

/-- Finite field multiplication, the bilinear map `(a, b) ↦ ab` of `K[y]/(g)`, whose output is
the remainder of the polynomial product on division by `g`. -/
noncomputable def finiteFieldMultiplication (K : Type*) [Field K] [Fintype K]
    (g : Polynomial K) :
    FiniteFieldExtensions K g →ₗ[K] FiniteFieldExtensions K g →ₗ[K] FiniteFieldExtensions K g :=
  LinearMap.mul K (FiniteFieldExtensions K g)

/-- Finite field squaring `a ↦ a^2 := aa`: the coordinates of `a^2` in the basis
`1, y, …, y^(n - 1)` as polynomials in the coordinates of `a`. -/
noncomputable def finiteFieldSquaring (n : ℕ) (K : Type*) [Field K] [Fintype K]
    (g : Polynomial K) (hdeg : g.degree ≤ n) (hcoeff : g.coeff n = 1) :
    Fin n → MvPolynomial (Fin n) K :=
  diagonalPolynomial (FiniteFieldExtensions.basis n K g hdeg hcoeff)
    (FiniteFieldExtensions.basis n K g hdeg hcoeff) (LinearMap.mul K (FiniteFieldExtensions K g))

/-- The Frobenius map `σ(a) := a^q` of `K[y]/(g)`, where `q` is the number of elements of `K`,
which is `K`-linear. -/
noncomputable def finiteFieldFrobenius (K : Type*) [Field K] [Fintype K] (g : Polynomial K) :
    FiniteFieldExtensions K g →ₗ[K] FiniteFieldExtensions K g :=
  (FiniteField.frobeniusAlgHom K (FiniteFieldExtensions K g)).toLinearMap

/-- The trace `Tr(a) := tr(M_a)` of `a` over `K`, the trace of the matrix `M_a` of multiplication
by `a` in the basis `1, y, …, y^(n - 1)`, as a linear map to `K`. For irreducible `g` it equals
`a + a^q + ⋯ + a^(q^(n-1))`. -/
noncomputable def finiteFieldTrace (n : ℕ) (K : Type*) [Field K] [Fintype K] (g : Polynomial K)
    (hdeg : g.degree ≤ n) (hcoeff : g.coeff n = 1) :
    FiniteFieldExtensions K g →ₗ[K] (Fin 1 → K) :=
  traceForm (FiniteFieldExtensions.basis n K g hdeg hcoeff)

/-- The norm `N(a) := det(M_a)` of `a` over `K`, where `M_a` is the matrix of multiplication by
`a` in the basis `1, y, …, y^(n - 1)`, as a polynomial in the coordinates of `a`. -/
noncomputable def finiteFieldNorm (n : ℕ) (K : Type*) [Field K] [Fintype K] (g : Polynomial K)
    (hdeg : g.degree ≤ n) (hcoeff : g.coeff n = 1) : Fin 1 → MvPolynomial (Fin n) K :=
  normPolynomial (FiniteFieldExtensions.basis n K g hdeg hcoeff)

/-- The inverse `a ↦ a⁻¹` in `K[y]/(g)`, as rational functions of the coordinates of `a`: the
coordinates of the inverse of the generic element, `adj(M_a) e_0 / det(M_a)`. At a nonzero `a` of
the field it takes the value `N(a)⁻¹ a^q a^(q^2) ⋯ a^(q^(n-1))` of the record. -/
noncomputable def finiteFieldInverse (n : ℕ) (K : Type*) [Field K] [Fintype K] (g : Polynomial K)
    (hdeg : g.degree ≤ n) (hcoeff : g.coeff n = 1) : Fin n → StraightLine.Division.RatFun n K :=
  inverseRational (FiniteFieldExtensions.basis n K g hdeg hcoeff)

end Catalogue
