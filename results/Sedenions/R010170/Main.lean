import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Sedenions

/-! Over every commutative ring with the strong rank condition in which `2` is invertible, the cross
product of pure sedenions is half the imaginary part of the commutator of the sedenions on pure
elements, so its tensor rank is at most that of the commutator. The bound `178` on the commutator is
the result R004936 of the catalogue. -/

namespace Sedenions.R010170

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition in which `2` is invertible, a
bound `178` on the tensor rank of the commutator of the sedenions is a bound on the tensor rank of
the cross product of pure sedenions. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] (h2 : IsUnit (2 : R))
    (h : bilinearRank (sedenionCommutator R) ≤ 178) :
      bilinearRank (pureSedenionCrossProduct R) ≤ 178 :=
  (CayleyDicksonAlgebras.bilinearRank_crossProduct_le_commutator 4 R h2).trans h

end Sedenions.R010170
