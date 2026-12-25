import OpenTanuki.Algebra.NaiveBounds
import Catalogue.TruncatedSkewPolynomialAlgebras

/-! For a finite field `K` and a monic polynomial `g` of degree `m` over `K`, the
commutator `[u, v] := uv - vu` of the truncated skew polynomial algebra `L[x; σ]/(x^n)` with
`L := K[y]/(g)` has tensor rank at most `(m n)²` over `K`: expanding both arguments in the basis
`y^a x^b` of size `m n` writes it with one multiplication for each pair of basis elements. -/

namespace TruncatedSkewPolynomialAlgebras.R009064

open OpenTanuki Catalogue Module

/-- For a finite field `K` and a polynomial `g` over `K` that is monic of degree `m`, the
commutator of `L[x; σ]/(x^n)` with `L = K[y]/(g)` has tensor rank at most `(m n)²` over `K`. -/
theorem main (m n : ℕ) (K : Type*) [Field K] [Fintype K] (g : Polynomial K) (hg : g.Monic)
    (hdeg : g.natDegree = m) :
    bilinearRank (truncatedSkewPolynomialCommutator m n K g hg hdeg) ≤ (m * n) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (truncatedSkewPolynomialCommutator m n K g hg hdeg)
  rw [finrank_eq_of_basis (TruncatedSkewPolynomialAlgebras.basis m n K g hg hdeg), ← pow_two] at h
  exact h

end TruncatedSkewPolynomialAlgebras.R009064
