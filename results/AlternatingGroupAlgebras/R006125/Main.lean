import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.AlternatingGroupAlgebras
import Catalogue.RankHelpers.GroupCommutatorBound
import Catalogue.Properties.AlternatingGroups

/-! Over every field, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `F[A_n]`, for
`n ≥ 4`, has tensor rank at least `2`. The group is not abelian, so besides the identity
`[1, 1] = 1` it has a commutator `[a, b] ≠ 1`, and the values `e_1` and `e_[a,b]` of the map are
linearly independent. -/

namespace AlternatingGroupAlgebras.R006125

open OpenTanuki Catalogue Module

/-- Over every field `F`, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `F[A_n]`, for
`n ≥ 4`, has tensor rank at least `2`. -/
theorem main (n : ℕ) (hn : 4 ≤ n) (F : Type*) [Field F] :
    2 ≤ bilinearRank (alternatingGroupAlgebraGroupCommutator n F) := by
  exact two_le_bilinearRank_groupCommutatorMap F (AlternatingGroups n)
    (AlternatingGroups.not_isCommutative hn)

end AlternatingGroupAlgebras.R006125
