import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Trigintaduonions

/-! Over every field of characteristic other than `2`, the cross product of pure trigintaduonions is
half the imaginary part of the commutator of the trigintaduonions on pure elements, so its tensor
rank is at most that of the commutator. The bound `294` on the commutator is the result R004950 of
the catalogue. -/

namespace Trigintaduonions.R010179

open OpenTanuki Catalogue Module

/-- Over every field `F` with `2 ≠ 0`, a bound `294` on the tensor rank of the commutator of the
trigintaduonions is a bound on the tensor rank of the cross product of pure trigintaduonions. -/
theorem main (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    (h : bilinearRank (trigintaduonionCommutator F) ≤ 294) :
      bilinearRank (pureTrigintaduonionCrossProduct F) ≤ 294 :=
  (CayleyDicksonAlgebras.bilinearRank_crossProduct_le_commutator 5 F (Ne.isUnit h2)).trans h

end Trigintaduonions.R010179
