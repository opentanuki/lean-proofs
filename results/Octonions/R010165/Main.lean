import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Octonions

/-! Over every field of characteristic other than `2`, the cross product of pure octonions is half
the imaginary part of the commutator of the octonions on pure elements, so its tensor rank is at
most that of the commutator. The bound `36` on the commutator is the result R004919 of the
catalogue. -/

namespace Octonions.R010165

open OpenTanuki Catalogue Module

/-- Over every field `F` with `2 ≠ 0`, a bound `36` on the tensor rank of the commutator of the
octonions is a bound on the tensor rank of the cross product of pure octonions. -/
theorem main (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    (h : bilinearRank (octonionCommutator F) ≤ 36) :
      bilinearRank (pureOctonionCrossProduct F) ≤ 36 :=
  (CayleyDicksonAlgebras.bilinearRank_crossProduct_le_commutator 3 F (Ne.isUnit h2)).trans h

end Octonions.R010165
