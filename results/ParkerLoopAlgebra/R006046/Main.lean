import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ParkerLoopAlgebra
import Catalogue.RankHelpers.CodeLoops
/-! Over every nonzero commutative ring, the right division `[a] / [b] := [a / b]` of the Parker
loop algebra, for the Parker loop of order `2^13 = 8192`, has tensor rank at most `67108864`. One
product suffices for each of the `67108864` pairs of basis elements. -/

namespace ParkerLoopAlgebra.R006046

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, the right division `[a] / [b] := [a / b]` of the Parker loop algebra has tensor
rank at most `67108864`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (parkerLoopAlgebraRightDivision R) ≤ 67108864 := by
  have h := bilinearRank_le_finrank_mul_finrank (parkerLoopAlgebraRightDivision R)
  rw [finrank_eq_of_basis (ParkerLoopAlgebra.basis R)] at h
  exact h.trans_eq (by ring)

end ParkerLoopAlgebra.R006046
