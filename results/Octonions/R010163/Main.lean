import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Octonions

/-! Over every field, the cross product of pure octonions has tensor rank at least `7`, the
dimension of its output: every standard basis vector `e_a` of the output is, up to sign, a value
`e_b × e_c` with `b` other than `a` and `c := a ⊕ b`, so the values span the output. -/

namespace Octonions.R010163

open OpenTanuki Catalogue Module

/-- Over every field `F`, the cross product of pure octonions has tensor rank at least `7`. -/
theorem main (F : Type*) [Field F] : 7 ≤ bilinearRank (pureOctonionCrossProduct F) :=
  CayleyDicksonAlgebras.le_bilinearRank_crossProduct 3 (by norm_num) F

end Octonions.R010163
