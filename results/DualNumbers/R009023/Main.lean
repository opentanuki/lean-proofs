import Catalogue.RankHelpers.QuadraticQuotients
import Catalogue.DualNumbers

/-! Over every commutative ring with the strong rank condition, which every nonzero
commutative ring has, multiplication of the dual numbers `R[ε]/(ε^2)` has tensor rank at most
`3`. Karatsuba's identity `(a + b ε)(c + d ε) = a c (1 - ε) + b d (ε^2 - ε) + (a + b)(c + d) ε`
uses three products of coordinates, as in every quotient of `R[x]` by a monic polynomial of
degree two. -/

namespace DualNumbers.R009023

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in
`R[ε]/(ε^2)` has tensor rank at most `3`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    haveI := Module.Free.of_basis (DualNumbers.basis R)
    haveI := Module.Finite.of_basis (DualNumbers.basis R)
    bilinearRank (dualNumberMultiplication R) ≤ 3 := by
  exact algebraRank_adjoinRoot_le_three _ (by compute_degree!) (by simp)

end DualNumbers.R009023
