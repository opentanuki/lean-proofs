import Catalogue.RankHelpers.QuadraticQuotients
import Catalogue.ComplexNumbers

/-! Over every commutative ring with the strong rank condition, which every nonzero
commutative ring has, complex multiplication in `R[i]/(i^2 + 1)` has tensor rank at most `3`.
Karatsuba's identity `(a + b i)(c + d i) = a c (1 - i) + b d (i^2 - i) + (a + b)(c + d) i`
uses three products of coordinates, as in every quotient of `R[x]` by a monic polynomial of
degree two. -/

namespace ComplexNumbers.R009015

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in
`R[i]/(i^2 + 1)` has tensor rank at most `3`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    haveI := Module.Free.of_basis (ComplexNumbers.basis R)
    haveI := Module.Finite.of_basis (ComplexNumbers.basis R)
    bilinearRank (complexMultiplication R) ≤ 3 := by
  exact algebraRank_adjoinRoot_le_three _ (by compute_degree!) (by simp [Polynomial.coeff_one])

end ComplexNumbers.R009015
