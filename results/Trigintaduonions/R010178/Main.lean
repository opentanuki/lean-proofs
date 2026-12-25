import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Trigintaduonions

/-! Over the real numbers, the cross product of pure trigintaduonions is half the imaginary part of
the commutator of the trigintaduonions on pure elements, so its tensor rank is at most that of the
commutator. The bound `360` on the commutator is the result R004948 of the catalogue. -/

namespace Trigintaduonions.R010178

open OpenTanuki Catalogue Module

/-- Over the real numbers, a bound `360` on the tensor rank of the commutator of the
trigintaduonions is a bound on the tensor rank of the cross product of pure trigintaduonions. -/
theorem main (h : bilinearRank (trigintaduonionCommutator ℝ) ≤ 360) :
    bilinearRank (pureTrigintaduonionCrossProduct ℝ) ≤ 360 :=
  (CayleyDicksonAlgebras.bilinearRank_crossProduct_le_commutator 5 ℝ
    (Ne.isUnit two_ne_zero)).trans h

end Trigintaduonions.R010178
