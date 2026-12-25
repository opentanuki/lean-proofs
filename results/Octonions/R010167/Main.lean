import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Octonions

/-! Over every commutative ring with the strong rank condition, the cross product of pure octonions
is the multiplication of the octonions restricted to pure elements and followed by the projection to
the imaginary part, so its tensor rank is at most that of the multiplication. The bound `24` on the
multiplication over every field of characteristic other than `2`, `3`, and `5` is the result R005001
of the catalogue. -/

namespace Octonions.R010167

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, a bound `24` on the tensor rank
of the multiplication of the octonions is a bound on the tensor rank of the cross product of pure
octonions. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R]
    (h : bilinearRank (octonionMultiplication R) ≤ 24) :
      bilinearRank (pureOctonionCrossProduct R) ≤ 24 :=
  (CayleyDicksonAlgebras.bilinearRank_crossProduct_le_multiplication 3 R).trans h

end Octonions.R010167
