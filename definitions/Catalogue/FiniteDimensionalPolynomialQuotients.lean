import Catalogue.Support.PolynomialCrypto
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The finite-dimensional quotients of polynomial rings and their maps: O000114 (Finite-dimensional
quotients of polynomial rings), M000314 (Multiplication in finite-dimensional polynomial quotients),
and M000667 (Squaring in finite-dimensional polynomial quotients).

The algebra is Mathlib's quotient `K[x_1, …, x_r] ⧸ I` for an ideal `I`, which for the record is
proper of finite codimension. The record's basis consists of the standard monomials of `I`, the
monomials that are not the leading monomial of any element of `I` for the graded reverse
lexicographic order with `x_1 > ⋯ > x_r`, listed in increasing order from `1`. This basis is not
constructed here: Mathlib provides `MonomialOrder` with the lexicographic and graded lexicographic
orders and division by a set of polynomials (`MonomialOrder.div_set`), but not the graded reverse
lexicographic order, and constructing the basis would also need the proof that the standard
monomials are linearly independent modulo `I` and span the quotient. So the squaring map takes the
basis `b` as a parameter, which for the record is the basis of standard monomials. Multiplication
needs no basis. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The quotient `K[x_1, …, x_r]/I` of the polynomial ring by an ideal `I`, which for the record
is proper of finite codimension. -/
abbrev FiniteDimensionalPolynomialQuotients (r : ℕ) (K : Type*) [Field K]
    (I : Ideal (MvPolynomial (Fin r) K)) : Type _ :=
  MvPolynomial (Fin r) K ⧸ I

/-- Multiplication in `K[x_1, …, x_r]/I`, the bilinear map `(u, v) ↦ uv`: the class of the product,
whose coordinates in the basis of standard monomials are those of the normal form `NF_I(uv)`. -/
noncomputable def polynomialQuotientMultiplication (r : ℕ) (K : Type*) [Field K]
    (I : Ideal (MvPolynomial (Fin r) K)) :
    FiniteDimensionalPolynomialQuotients r K I →ₗ[K]
      FiniteDimensionalPolynomialQuotients r K I →ₗ[K] FiniteDimensionalPolynomialQuotients r K I :=
  LinearMap.mul K (FiniteDimensionalPolynomialQuotients r K I)

/-- Squaring in `K[x_1, …, x_r]/I`, `u ↦ NF_I(uu)`: the coordinates of `u^2` in the basis `b` as
polynomials in the coordinates of `u`, where for the record `b` is the basis of standard monomials
ordered by the graded reverse lexicographic order with `x_1 > ⋯ > x_r`. -/
noncomputable def polynomialQuotientSquaring (r : ℕ) (K : Type*) [Field K]
    (I : Ideal (MvPolynomial (Fin r) K)) {d : ℕ}
    (b : Basis (Fin d) K (FiniteDimensionalPolynomialQuotients r K I)) :
    Fin d → MvPolynomial (Fin d) K :=
  diagonalPolynomial b b (LinearMap.mul K (FiniteDimensionalPolynomialQuotients r K I))

end Catalogue
