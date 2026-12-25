import OpenTanuki.Algebra.NaiveBounds
import Catalogue.FiniteFieldExtensions

/-! For a finite field `K` and a monic polynomial `g` of degree `n` over `K`,
multiplication in `K[y]/(g)` has tensor rank at most `n²` over `K`: expanding both factors in the
basis `1, y, …, y^(n - 1)` writes the product with one multiplication for each pair of basis
elements. Irreducibility of `g` is not needed. -/

namespace FiniteFieldExtensions.R009026

open OpenTanuki Catalogue Module

/-- For a finite field `K` and a polynomial `g` over `K` that is monic of degree `n`, given
by `g.degree ≤ n` and `g.coeff n = 1`, multiplication in `K[y]/(g)` has tensor rank at most `n²`
over `K`. -/
theorem main (n : ℕ) (K : Type*) [Field K] [Fintype K] (g : Polynomial K) (hdeg : g.degree ≤ n)
    (hcoeff : g.coeff n = 1) :
    haveI := Module.Finite.of_basis (FiniteFieldExtensions.basis n K g hdeg hcoeff)
    bilinearRank (finiteFieldMultiplication K g) ≤ n ^ 2 := by
  have := Module.Finite.of_basis (FiniteFieldExtensions.basis n K g hdeg hcoeff)
  have h := algebraRank_le_finrank_mul_finrank (R := K) (A := FiniteFieldExtensions K g)
  rw [finrank_eq_of_basis (FiniteFieldExtensions.basis n K g hdeg hcoeff), ← pow_two] at h
  exact h

end FiniteFieldExtensions.R009026
