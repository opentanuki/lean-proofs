import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.LinearizedPolynomialAlgebras

/-! For a finite field `K` with `q` elements and a monic irreducible polynomial `g` of
degree `m` over `K`, evaluation `(A, β) ↦ A(β)` of linearized polynomials over `L = K[y]/(g)` at
elements of `L` has tensor rank at least `m²` over `K`. A linearized polynomial whose values on
`L` all vanish is zero, by the independence of the distinct characters `β ↦ β^(q^i)`, so the map
`A ↦ (β ↦ A(β))` is injective on the algebra of linearized polynomials, of dimension `m²`, and the
rank of a bilinear map is at least the dimension of the range of this flattening. -/

namespace FiniteFieldExtensions.R009046

open OpenTanuki Catalogue Module

/-- For a finite field `K` and an irreducible polynomial `g` over `K` that is monic of
degree `m`, evaluation of linearized polynomials over `K[y]/(g)` has tensor rank at least `m²`
over `K`. -/
theorem main (m : ℕ) (K : Type*) [Field K] [Fintype K] (g : Polynomial K) (hg : Irreducible g)
    (hmon : g.Monic) (hdeg : g.natDegree = m) :
    haveI : Module.Finite K (AdjoinRoot g) := hmon.finite_adjoinRoot
    m ^ 2 ≤ bilinearRank (linearizedPolynomialEvaluation m K g) := by
  have : Module.Finite K (AdjoinRoot g) := hmon.finite_adjoinRoot
  have h := finrank_le_bilinearRank_of_injective (linearizedPolynomialEvaluation m K g)
    (LinearizedPolynomialAlgebras.evaluation_injective hg hmon hdeg)
  have hdim : finrank K (LinearizedPolynomialAlgebras m K g) = m ^ 2 := by
    rw [finrank_eq_of_basis (LinearizedPolynomialAlgebras.basis m K g)]
    ring
  rw [hdim] at h
  exact h

end FiniteFieldExtensions.R009046
