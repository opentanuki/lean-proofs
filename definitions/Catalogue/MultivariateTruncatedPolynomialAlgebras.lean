import Catalogue.Support.PolynomialCrypto

/-! The multivariate truncated polynomial algebras and their maps: O000112 (Multivariate truncated
polynomial algebras), M000312 (Multivariate truncated polynomial multiplication), M000664
(Multivariate truncated polynomial squaring), M001005 (Bivariate truncated polynomial
multiplication), and M000043 (Multivariate truncated polynomial inverse).

The algebra `R[x_1, …, x_r]/(x_1^{n_1}, …, x_r^{n_r})` is `StructAlg R T` on the coordinates of the
monomials `x^α` with `0 ≤ α_i < n_i`, listed in lexicographic order of the exponent vectors: the
monomial of index `a < n_1 ⋯ n_r` has the exponents `mixedDigit n a`, the digits of `a` in the mixed
radix `n_1, …, n_r` with `α_1` the most significant. The structure constants `T a b c` are `1`
when `α + β = γ` for the exponent vectors of `a`, `b`, `c`, and `0` otherwise. The record says the
algebra is associative, commutative, and unital; associativity and the identity `e_0 = x^0` are
not proved here, since they need the bijection between indices and exponent vectors, so the algebra
has no `Ring` instance, and the inverse computes powers with `coordPowFrom` from the coordinates of
`x^0`. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Finset

/-- Digit `t` of `a` in the mixed radix `n_1, …, n_r` with the first digit most significant:
`⌊a / ∏_{s > t} n_s⌋ mod n_t`, the exponent of `x_{t+1}` in the monomial of index `a`. -/
def mixedDigit {r : ℕ} (n : Fin r → ℕ) (a : ℕ) (t : Fin r) : ℕ :=
  a / (∏ s ∈ univ.filter (fun s => t < s), n s) % n t

/-- The structure constants of `R[x_1, …, x_r]/(x_1^{n_1}, …, x_r^{n_r})` in the monomial basis:
`x^α x^β = x^(α+β)` when `α_i + β_i < n_i` for every `i` and `0` otherwise. -/
def MultivariateTruncatedPolynomialAlgebras.tensor (r : ℕ) (n : Fin r → ℕ) (R : Type*)
    [CommRing R] : Tensor (∏ i, n i) (∏ i, n i) (∏ i, n i) R :=
  fun a b c => if ∀ t, mixedDigit n a t + mixedDigit n b t = mixedDigit n c t then 1 else 0

/-- The multivariate truncated polynomial algebra `R[x_1, …, x_r]/(x_1^{n_1}, …, x_r^{n_r})`, with
the monomials `x^α`, `0 ≤ α_i < n_i`, in lexicographic order as basis. The record asks for positive
`n_i`. -/
abbrev MultivariateTruncatedPolynomialAlgebras (r : ℕ) (n : Fin r → ℕ) (R : Type*) [CommRing R] :
    Type _ :=
  StructAlg R (MultivariateTruncatedPolynomialAlgebras.tensor r n R)

/-- The basis of monomials `x^α` of the multivariate truncated polynomial algebra, in
lexicographic order of the exponent vectors. -/
noncomputable def MultivariateTruncatedPolynomialAlgebras.basis (r : ℕ) (n : Fin r → ℕ)
    (R : Type*) [CommRing R] :
    Basis (Fin (∏ i, n i)) R (MultivariateTruncatedPolynomialAlgebras r n R) :=
  StructAlg.basis

/-- Multivariate truncated polynomial multiplication, the bilinear map `(u, v) ↦ uv` with
`w_γ := ∑_{α + β = γ} u_α v_β`. -/
noncomputable def multivariateTruncatedPolynomialMultiplication (r : ℕ) (n : Fin r → ℕ)
    (R : Type*) [CommRing R] :
    MultivariateTruncatedPolynomialAlgebras r n R →ₗ[R]
      MultivariateTruncatedPolynomialAlgebras r n R →ₗ[R]
        MultivariateTruncatedPolynomialAlgebras r n R :=
  LinearMap.mul R (MultivariateTruncatedPolynomialAlgebras r n R)

/-- Bivariate truncated polynomial multiplication in `R[x, y]/(x^a, y^b)`, the bilinear map
`(u, v) ↦ uv` with `w_{kl} := ∑_{i + i' = k} ∑_{j + j' = l} u_{ij} v_{i'j'}`, where `u_{ij}` is the
coefficient of `x^i y^j`, of index `b i + j`. -/
noncomputable def bivariateTruncatedPolynomialMultiplication (a b : ℕ) (R : Type*) [CommRing R] :
    MultivariateTruncatedPolynomialAlgebras 2 ![a, b] R →ₗ[R]
      MultivariateTruncatedPolynomialAlgebras 2 ![a, b] R →ₗ[R]
        MultivariateTruncatedPolynomialAlgebras 2 ![a, b] R :=
  LinearMap.mul R (MultivariateTruncatedPolynomialAlgebras 2 ![a, b] R)

/-- Multivariate truncated polynomial squaring `u ↦ u^2`: the coordinates
`w_γ := ∑_{α + β = γ} u_α u_β` as polynomials in the coordinates of `u`. -/
noncomputable def multivariateTruncatedPolynomialSquaring (r : ℕ) (n : Fin r → ℕ) (R : Type*)
    [CommRing R] : Fin (∏ i, n i) → MvPolynomial (Fin (∏ i, n i)) R :=
  diagonalPolynomial (MultivariateTruncatedPolynomialAlgebras.basis r n R)
    (MultivariateTruncatedPolynomialAlgebras.basis r n R)
    (LinearMap.mul R (MultivariateTruncatedPolynomialAlgebras r n R))

/-- The multivariate truncated polynomial inverse over a field `F`, as rational functions of the
coordinates of `u = u_0 + w` with `u_0` the coefficient of `x^0` (index `0`) and `w` the rest:
`u⁻¹ := ∑ j ≤ D, (-1)^j u_0^(-j-1) w^j` with `D := ∑ i, (n_i - 1)`, where `w^0` has the coordinates
of `x^0` and `w^(j+1) := w^j w`. The record asks for positive `n_i`, which give `hn`. -/
noncomputable def multivariateTruncatedPolynomialInverse (r : ℕ) (n : Fin r → ℕ) (F : Type*)
    [Field F] (hn : 0 < ∏ i, n i) : Fin (∏ i, n i) → StraightLine.Division.RatFun (∏ i, n i) F :=
  let x := StraightLine.Division.vars (∏ i, n i) F
  let w : Fin (∏ i, n i) → StraightLine.Division.RatFun (∏ i, n i) F :=
    fun i => if (i : ℕ) = 0 then 0 else x i
  fun o => ∑ j ∈ range (∑ i, (n i - 1) + 1), (-1) ^ j * (x ⟨0, hn⟩)⁻¹ ^ (j + 1) *
    coordPowFrom (MultivariateTruncatedPolynomialAlgebras.basis r n F) _ (Pi.single ⟨0, hn⟩ 1) w j o

end Catalogue
