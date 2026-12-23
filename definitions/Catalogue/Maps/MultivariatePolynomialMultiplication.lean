import Catalogue.Basic

/-! Multivariate polynomial multiplication: M001463 (Multivariate polynomial multiplication). -/

namespace Catalogue

open OpenTanuki

/-- Digit `t` of `k` in base `m` with `r` digits, the most significant first:
`⌊k / m^(r - 1 - t)⌋ mod m`. It is the exponent of `x_{t+1}` in the monomial with index `k` when
the exponent vectors with entries below `m` are listed in lexicographic order. -/
def lexDigit (r m k : ℕ) (t : Fin r) : ℕ :=
  k / m ^ (r - 1 - t) % m

/-- The structure tensor of multivariate polynomial multiplication: the coefficient of
`u_α v_β` in `w_γ` is `1` when `α + β = γ` and `0` otherwise, with the exponent vectors read from
the indices by `lexDigit`. -/
def MultivariatePolynomialMultiplication.tensor (r m n : ℕ) (R : Type*) [CommRing R] :
    Tensor (m ^ r) (n ^ r) ((m + n - 1) ^ r) R :=
  fun a b c =>
    if ∀ t, lexDigit r m a t + lexDigit r n b t = lexDigit r (m + n - 1) c t then 1 else 0

/-- Multivariate polynomial multiplication in `r` variables of a polynomial of degree less than `m`
in each variable by one of degree less than `n` in each variable: the coefficients are indexed by
the exponent vectors in lexicographic order, and `w_γ := ∑_{α + β = γ} u_α v_β` for every `γ` with
`γ_i ≤ m + n - 2`. -/
def multivariatePolynomialMultiplication (r m n : ℕ) (R : Type*) [CommRing R] :
    (Fin (m ^ r) → R) →ₗ[R] (Fin (n ^ r) → R) →ₗ[R] (Fin ((m + n - 1) ^ r) → R) :=
  tensorBilin (MultivariatePolynomialMultiplication.tensor r m n R)

end Catalogue
