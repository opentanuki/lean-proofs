import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.MetacyclicGroupAlgebras
import Catalogue.RankHelpers.GroupCommutatorBound
import Catalogue.Properties.MetacyclicGroups

/-! Over every field, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `F[G]`, for `n ≥ 2`
and `r ≢ 1 (mod m)`, has tensor rank at least `2`. The group is not abelian, so besides the identity
`[1, 1] = 1` it has a commutator `[a, b] ≠ 1`, and the values `e_1` and `e_[a,b]` of the map are
linearly independent. -/

namespace MetacyclicGroupAlgebras.R006126

open OpenTanuki Catalogue Module

/-- Over every field `F`, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `F[G]`, for
`n ≥ 2` and `r ≢ 1 (mod m)`, has tensor rank at least `2`. -/
theorem main (m n r t : ℕ) [NeZero m] [NeZero n] [Fact ((r : ZMod m) ^ n = 1)] [Fact ((t : ZMod m) *
    r = t)] (hn2 : 2 ≤ n) (hr : (r : ZMod m) ≠ 1) (F : Type*) [Field F] :
    2 ≤ bilinearRank (metacyclicGroupAlgebraGroupCommutator m n r t F) := by
  exact two_le_bilinearRank_groupCommutatorMap F (MetacyclicGroups m n r t)
    (fun h => hr (MetacyclicGroups.r_eq_one_of_isCommutative m n r t hn2 h))

end MetacyclicGroupAlgebras.R006126
