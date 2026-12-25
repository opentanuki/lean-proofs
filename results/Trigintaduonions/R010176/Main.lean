import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Trigintaduonions

/-! Over every commutative ring with the strong rank condition in which `2` is invertible, the cross
product of pure trigintaduonions is half the imaginary part of the commutator of the
trigintaduonions on pure elements, so its tensor rank is at most that of the commutator. The bound
`490` on the commutator is the result R004951 of the catalogue. -/

namespace Trigintaduonions.R010176

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition in which `2` is invertible, a
bound `490` on the tensor rank of the commutator of the trigintaduonions is a bound on the tensor
rank of the cross product of pure trigintaduonions. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] (h2 : IsUnit (2 : R))
    (h : bilinearRank (trigintaduonionCommutator R) ≤ 490) :
      bilinearRank (pureTrigintaduonionCrossProduct R) ≤ 490 :=
  (CayleyDicksonAlgebras.bilinearRank_crossProduct_le_commutator 5 R h2).trans h

end Trigintaduonions.R010176
