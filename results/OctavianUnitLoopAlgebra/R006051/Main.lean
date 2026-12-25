import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.OctavianUnitLoopAlgebra

/-! Over every nonzero commutative ring, the left division `[a] \ [b] := [a \ b]` of the unit
octavian loop algebra, for the loop of the 240 unit octavians, has tensor rank at most `57600`. One
product suffices for each of the `57600` pairs of basis elements. -/

namespace OctavianUnitLoopAlgebra.R006051

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, the left division `[a] \ [b] := [a \ b]` of the unit octavian loop algebra has
tensor rank at most `57600`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (unitOctavianLoopAlgebraLeftDivision R) ≤ 57600 := by
  have h := bilinearRank_le_finrank_mul_finrank (unitOctavianLoopAlgebraLeftDivision R)
  rw [finrank_eq_of_basis (OctavianUnitLoopAlgebra.basis R)] at h
  exact h.trans_eq (by ring)

end OctavianUnitLoopAlgebra.R006051
