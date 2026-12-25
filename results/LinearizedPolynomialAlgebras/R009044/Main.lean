import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank
import Catalogue.Properties.LinearizedPolynomialAlgebras

/-! For a finite field `K` with `q` elements and a monic irreducible polynomial `g` of
degree `m ≥ 1` over `K`, composition of linearized polynomials over `L = K[y]/(g)` modulo
`z^(q^m) - z` has tensor rank at least `2 m² - 1` over `K`. Evaluation identifies the algebra with
the `K`-linear endomorphisms of `L`, so it is simple of dimension `m²`, and a simple algebra of
dimension `n` has multiplication rank at least `2 n - 1` by the Alder–Strassen bound. -/

namespace LinearizedPolynomialAlgebras.R009044

open OpenTanuki Catalogue Module

/-- For a finite field `K` and an irreducible polynomial `g` over `K` that is monic of
degree `m ≥ 1`, composition in the algebra of linearized polynomials over `K[y]/(g)` has tensor
rank at least `2 m² - 1` over `K`. -/
theorem main (m : ℕ) (hm : 0 < m) (K : Type*) [Field K] [Fintype K] (g : Polynomial K)
    (hg : Irreducible g) (hmon : g.Monic) (hdeg : g.natDegree = m) :
    2 * m ^ 2 - 1 ≤ bilinearRank (linearizedPolynomialComposition m K g) := by
  let := LinearizedPolynomialAlgebras.ring hm K hg hmon hdeg
  let := Algebra.ofModule (R := K) (A := LinearizedPolynomialAlgebras m K g)
    smul_mul_assoc mul_smul_comm
  have : IsSimpleRing (LinearizedPolynomialAlgebras m K g) :=
    LinearizedPolynomialAlgebras.isSimple hm K hg hmon hdeg
  have h := algebraRank_alderStrassen_simple K (LinearizedPolynomialAlgebras m K g)
  have hdim : finrank K (LinearizedPolynomialAlgebras m K g) = m ^ 2 := by
    rw [finrank_eq_of_basis (LinearizedPolynomialAlgebras.basis m K g)]
    ring
  rw [hdim] at h
  exact h

end LinearizedPolynomialAlgebras.R009044
