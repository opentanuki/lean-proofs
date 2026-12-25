import OpenTanuki.Algebra.NaiveBounds
import Catalogue.LinearizedPolynomialAlgebras

/-! For a finite field `K` and a polynomial `g` over `K`, composition of linearized
polynomials over `L = K[y]/(g)` modulo `z^(q^m) - z` has tensor rank at most `(m²)² = m⁴`: expanding both factors in the
basis `y^a z^(q^b)` of size `m²` writes the product with one multiplication for each pair of basis elements. -/

namespace LinearizedPolynomialAlgebras.R009045

open OpenTanuki Catalogue Module

/-- For a finite field `K` and a polynomial `g` over `K`, composition in the algebra of
linearized polynomials over `K[y]/(g)` has tensor rank at most `m⁴` over `K`. -/
theorem main (m : ℕ) (K : Type*) [Field K] [Fintype K] (g : Polynomial K) :
    bilinearRank (linearizedPolynomialComposition m K g) ≤ m ^ 4 := by
  have h := algebraRank_le_finrank_mul_finrank (R := K) (A := LinearizedPolynomialAlgebras m K g)
  rw [finrank_eq_of_basis (LinearizedPolynomialAlgebras.basis m K g)] at h
  exact h.trans_eq (by ring)

end LinearizedPolynomialAlgebras.R009045
