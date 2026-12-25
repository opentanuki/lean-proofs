import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Sedenions

/-! Over the real numbers, the cross product of pure sedenions is half the imaginary part of the
commutator of the sedenions on pure elements, so its tensor rank is at most that of the commutator.
The bound `114` on the commutator is the result R004933 of the catalogue. -/

namespace Sedenions.R010172

open OpenTanuki Catalogue Module

/-- Over the real numbers, a bound `114` on the tensor rank of the commutator of the sedenions is a
bound on the tensor rank of the cross product of pure sedenions. -/
theorem main (h : bilinearRank (sedenionCommutator ℝ) ≤ 114) :
    bilinearRank (pureSedenionCrossProduct ℝ) ≤ 114 :=
  (CayleyDicksonAlgebras.bilinearRank_crossProduct_le_commutator 4 ℝ
    (Ne.isUnit two_ne_zero)).trans h

end Sedenions.R010172
