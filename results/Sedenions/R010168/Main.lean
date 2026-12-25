import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Sedenions

/-! Over every field, the cross product of pure sedenions has tensor rank at least `15`, the
dimension of its output: every standard basis vector `e_a` of the output is, up to sign, a value
`e_b × e_c` with `b` other than `a` and `c := a ⊕ b`, so the values span the output. -/

namespace Sedenions.R010168

open OpenTanuki Catalogue Module

/-- Over every field `F`, the cross product of pure sedenions has tensor rank at least `15`. -/
theorem main (F : Type*) [Field F] : 15 ≤ bilinearRank (pureSedenionCrossProduct F) :=
  CayleyDicksonAlgebras.le_bilinearRank_crossProduct 4 (by norm_num) F

end Sedenions.R010168
