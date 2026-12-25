import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.SimpleBolLoopOrder96Algebra

/-! Over every nonzero commutative ring, the right division `[a] / [b] := [a / b]` of `R[B_96]`, for
the simple Bol loop `B_96` of order 96, has tensor rank at most `9216`. One product suffices for
each of the `9216` pairs of basis elements. -/

namespace SimpleBolLoopOrder96Algebra.R006039

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, the right division `[a] / [b] := [a / b]` of `R[B_96]` has tensor rank at most
`9216`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (simpleBolLoopAlgebraRightDivision R) ≤ 9216 := by
  have h := bilinearRank_le_finrank_mul_finrank (simpleBolLoopAlgebraRightDivision R)
  rw [finrank_eq_of_basis (SimpleBolLoopOrder96Algebra.basis R)] at h
  exact h.trans_eq (by ring)

end SimpleBolLoopOrder96Algebra.R006039
