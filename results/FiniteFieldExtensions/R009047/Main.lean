import OpenTanuki.Algebra.NaiveBounds
import Catalogue.LinearizedPolynomialAlgebras

/-! For a finite field `K` and a monic polynomial `g` of degree `m` over `K`, evaluation
`(A, β) ↦ A(β)` of linearized polynomials over `L = K[y]/(g)` at elements of `L` has tensor rank
at most `m²` over `K`. Expanding the second argument `β` in a basis of `L` and taking the
coordinates of the output writes the map with one multiplication for each basis element of `L`
and each output coordinate, `m · m` in all. -/

namespace FiniteFieldExtensions.R009047

open OpenTanuki Catalogue Module

/-- For a finite field `K` and a polynomial `g` over `K` that is monic of degree `m`,
evaluation of linearized polynomials over `K[y]/(g)` has tensor rank at most `m²` over `K`. -/
theorem main (m : ℕ) (K : Type*) [Field K] [Fintype K] (g : Polynomial K) (hmon : g.Monic)
    (hdeg : g.natDegree = m) :
    haveI : Module.Finite K (AdjoinRoot g) := hmon.finite_adjoinRoot
    bilinearRank (linearizedPolynomialEvaluation m K g) ≤ m ^ 2 := by
  have : Module.Finite K (AdjoinRoot g) := hmon.finite_adjoinRoot
  have h := bilinearRank_le_finrank_output_mul_finrank (linearizedPolynomialEvaluation m K g)
  have hL : finrank K (AdjoinRoot g) = m := by
    rw [(AdjoinRoot.powerBasis' hmon).finrank]
    exact hdeg
  exact h.trans_eq (by rw [hL]; ring)

end FiniteFieldExtensions.R009047
