import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Sedenions

/-! Over every field of characteristic other than `2`, the cross product of pure sedenions is half
the imaginary part of the commutator of the sedenions on pure elements, so its tensor rank is at
most that of the commutator. The bound `102` on the commutator is the result R004935 of the
catalogue. -/

namespace Sedenions.R010173

open OpenTanuki Catalogue Module

/-- Over every field `F` with `2 ≠ 0`, a bound `102` on the tensor rank of the commutator of the
sedenions is a bound on the tensor rank of the cross product of pure sedenions. -/
theorem main (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    (h : bilinearRank (sedenionCommutator F) ≤ 102) :
      bilinearRank (pureSedenionCrossProduct F) ≤ 102 :=
  (CayleyDicksonAlgebras.bilinearRank_crossProduct_le_commutator 4 F (Ne.isUnit h2)).trans h

end Sedenions.R010173
