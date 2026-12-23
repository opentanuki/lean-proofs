import Catalogue.Support.HopfQuiverLocal

/-! The truncated skew polynomial algebras and their maps: O000123 (Truncated skew polynomial
algebras), M000323 (Truncated skew polynomial multiplication), M000683 (Truncated skew polynomial
squaring), and M000684 (Truncated skew polynomial commutator).

For a finite field `K` with `q` elements and a monic polynomial `g` of degree `m` over `K`, let
`L := K[y]/(g)` (Mathlib's `AdjoinRoot g`, with the basis `1, y, …, y^(m-1)` of
`monicQuotientBasis`) and `σ(a) := a^q`. The algebra `L[x; σ]/(x^n)` over `K` has the basis
`y^a x^b` with `0 ≤ a < m` and `0 ≤ b < n`, ordered first by `b` and then by `a`, so that `y^a x^b`
has the index `m b + a`; the product `(y^a x^i)(y^c x^j) := y^a σ^i(y^c) x^(i+j)`, read as `0` when
`i + j ≥ n`, has as coefficients the coordinates of `y^a (y^c)^(q^i)` in the basis of `L`. The
record takes `g` irreducible, so that `L` is the field with `q^m` elements; the definitions are given
for every monic `g` of degree `m`. No `Ring` instance is given: associativity is not proved here. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal Polynomial

namespace TruncatedSkewPolynomialAlgebras

/-- The numbering of the basis: the index `m b + a` stands for `y^a x^b`, as the pair `(b, a)`. -/
def indexEquiv (m n : ℕ) : Fin (m * n) ≃ Fin n × Fin m :=
  (finCongr (mul_comm m n)).trans finProdFinEquiv.symm

/-- The structure constants of `L[x; σ]/(x^n)` in the basis `y^a x^b`: the coefficient of
`y^e x^k` in `(y^a x^i)(y^c x^j)` is the coordinate `e` of `y^a (y^c)^(q^i)` in the basis
`1, y, …, y^(m-1)` of `L` when `i + j = k`, and `0` otherwise. -/
noncomputable def tensor (m n : ℕ) (K : Type*) [Field K] [Fintype K] (g : K[X]) (hg : g.Monic)
    (hdeg : g.natDegree = m) : Tensor (m * n) (m * n) (m * n) K :=
  fun u v w =>
    let x := indexEquiv m n u
    let x' := indexEquiv m n v
    let x'' := indexEquiv m n w
    if (x.1 : ℕ) + x'.1 = x''.1 then
      (monicQuotientBasis g m (hdeg ▸ degree_le_natDegree) (hdeg ▸ hg.coeff_natDegree)).repr
        (AdjoinRoot.root g ^ (x.2 : ℕ) * (AdjoinRoot.root g ^ (x'.2 : ℕ)) ^ (Fintype.card K ^ (x.1 : ℕ)))
        x''.2
    else 0

end TruncatedSkewPolynomialAlgebras

/-- The truncated skew polynomial algebra `L[x; σ]/(x^n)` over a finite field `K` with `q`
elements, for `L := K[y]/(g)` and the Frobenius `σ(a) := a^q`: the polynomials `∑ a_i x^i` with
coefficients in `L`, multiplied by the rule `xa = σ(a)x` and truncated at `x^n`, as an algebra
over `K` with the basis `y^a x^b`. -/
abbrev TruncatedSkewPolynomialAlgebras (m n : ℕ) (K : Type*) [Field K] [Fintype K] (g : K[X])
    (hg : g.Monic) (hdeg : g.natDegree = m) : Type _ :=
  StructAlg K (TruncatedSkewPolynomialAlgebras.tensor m n K g hg hdeg)

/-- The basis `y^a x^b` of `L[x; σ]/(x^n)`, ordered first by `b` and then by `a`: the element with
index `m b + a` is `y^a x^b`. -/
noncomputable def TruncatedSkewPolynomialAlgebras.basis (m n : ℕ) (K : Type*) [Field K] [Fintype K]
    (g : K[X]) (hg : g.Monic) (hdeg : g.natDegree = m) :
    Basis (Fin (m * n)) K (TruncatedSkewPolynomialAlgebras m n K g hg hdeg) :=
  StructAlg.basis

/-- Truncated skew polynomial multiplication `(u, v) ↦ uv`, whose coefficients are
`w_k := ∑_{i=0}^{k} u_i σ^i(v_{k-i})` in `L`. -/
noncomputable def truncatedSkewPolynomialMultiplication (m n : ℕ) (K : Type*) [Field K] [Fintype K]
    (g : K[X]) (hg : g.Monic) (hdeg : g.natDegree = m) :
    TruncatedSkewPolynomialAlgebras m n K g hg hdeg →ₗ[K] TruncatedSkewPolynomialAlgebras m n K g hg hdeg →ₗ[K]
      TruncatedSkewPolynomialAlgebras m n K g hg hdeg :=
  LinearMap.mul K (TruncatedSkewPolynomialAlgebras m n K g hg hdeg)

/-- Truncated skew polynomial squaring `u ↦ uu`: the coordinates of `w_k := ∑_{i=0}^{k} u_i σ^i(u_{k-i})`
in the basis `y^a x^b`, as polynomials in the coordinates of `u`. -/
noncomputable def truncatedSkewPolynomialSquaring (m n : ℕ) (K : Type*) [Field K] [Fintype K]
    (g : K[X]) (hg : g.Monic) (hdeg : g.natDegree = m) :
    Fin (m * n) → MvPolynomial (Fin (m * n)) K :=
  diagonalPolynomial (TruncatedSkewPolynomialAlgebras.basis m n K g hg hdeg)
    (TruncatedSkewPolynomialAlgebras.basis m n K g hg hdeg)
    (LinearMap.mul K (TruncatedSkewPolynomialAlgebras m n K g hg hdeg))

/-- The truncated skew polynomial commutator `(u, v) ↦ uv - vu`, with coefficients
`w_k := ∑_{i=0}^{k} (u_i σ^i(v_{k-i}) - v_i σ^i(u_{k-i}))`. -/
noncomputable def truncatedSkewPolynomialCommutator (m n : ℕ) (K : Type*) [Field K] [Fintype K]
    (g : K[X]) (hg : g.Monic) (hdeg : g.natDegree = m) :
    TruncatedSkewPolynomialAlgebras m n K g hg hdeg →ₗ[K] TruncatedSkewPolynomialAlgebras m n K g hg hdeg →ₗ[K]
      TruncatedSkewPolynomialAlgebras m n K g hg hdeg :=
  LinearMap.mul K (TruncatedSkewPolynomialAlgebras m n K g hg hdeg) -
    (LinearMap.mul K (TruncatedSkewPolynomialAlgebras m n K g hg hdeg)).flip

end Catalogue
