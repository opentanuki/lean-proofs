import Catalogue.RankHelpers.CayleyDicksonCrossProducts
import Catalogue.Trigintaduonions

/-! Over every field, the cross product of pure trigintaduonions has tensor rank at least `31`, the
dimension of its output: every standard basis vector `e_a` of the output is, up to sign, a value
`e_b × e_c` with `b` other than `a` and `c := a ⊕ b`, so the values span the output. -/

namespace Trigintaduonions.R010174

open OpenTanuki Catalogue Module

/-- Over every field `F`, the cross product of pure trigintaduonions has tensor rank at least `31`.
-/
theorem main (F : Type*) [Field F] : 31 ≤ bilinearRank (pureTrigintaduonionCrossProduct F) :=
  CayleyDicksonAlgebras.le_bilinearRank_crossProduct 5 (by norm_num) F

end Trigintaduonions.R010174
