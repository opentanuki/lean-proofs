import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank
import Catalogue.Properties.TruncatedSkewPolynomialAlgebras

/-! For a finite field `K` with `q` elements, a monic irreducible polynomial `g` of degree
`m` over `K`, and `n ≥ 1`, multiplication in the truncated skew polynomial algebra `L[x; σ]/(x^n)`
with `L := K[y]/(g)` and `σ(a) := a^q` has tensor rank at least `2 m n - 1` over `K`. The algebra
has the basis `y^a x^b` of size `m n`, the elements without a term in `x^0` form its only maximal
ideal, and a local algebra of dimension `N` has multiplication rank at least `2 N - 1` by the
Alder–Strassen bound. -/

namespace TruncatedSkewPolynomialAlgebras.R009065

open OpenTanuki Catalogue Module

/-- For a finite field `K`, an irreducible polynomial `g` over `K` that is monic of degree
`m`, and `n ≥ 1`, multiplication in `L[x; σ]/(x^n)` with `L = K[y]/(g)` has tensor rank at least
`2 m n - 1` over `K`. -/
theorem main (m n : ℕ) (hn : 0 < n) (K : Type*) [Field K] [Fintype K] (g : Polynomial K)
    (hg : g.Monic) (hdeg : g.natDegree = m) (hirr : Irreducible g) :
    2 * m * n - 1 ≤ bilinearRank (truncatedSkewPolynomialMultiplication m n K g hg hdeg) := by
  have : IsLocalRing (TruncatedSkewPolynomialAlgebras m n K g hg hdeg) :=
    TruncatedSkewPolynomialAlgebras.isLocal n hn K g hg hdeg hirr
  have h := algebraRank_alderStrassen_local K (TruncatedSkewPolynomialAlgebras m n K g hg hdeg)
  rw [finrank_eq_of_basis (TruncatedSkewPolynomialAlgebras.basis m n K g hg hdeg), ← mul_assoc] at h
  exact h

end TruncatedSkewPolynomialAlgebras.R009065
