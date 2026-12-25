import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.SpecialLinearGroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.FiniteLinearGroups
import Catalogue.RankHelpers.GroupCommutatorBound
import Catalogue.Properties.SpecialLinearGroupsOverFiniteFields

/-! Over every field, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `F[SL_n(q)]`, for
`n ≥ 2` and a finite field `K` with `q` elements, has tensor rank at least `2`. The group is not
abelian, so besides the identity `[1, 1] = 1` it has a commutator `[a, b] ≠ 1`, and the values `e_1`
and `e_[a,b]` of the map are linearly independent. -/

namespace SpecialLinearGroupAlgebrasOverFiniteFields.R006129

open OpenTanuki Catalogue Module

/-- Over every field `F`, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `F[SL_n(q)]`,
for `n ≥ 2` and a finite field `K`, has tensor rank at least `2`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (K : Type) [Field K] [Fintype K] (F : Type*) [Field F] :
    2 ≤ bilinearRank (finiteSpecialLinearGroupAlgebraGroupCommutator n K F) := by
  exact two_le_bilinearRank_groupCommutatorMap F (SpecialLinearGroupsOverFiniteFields n K)
    (SpecialLinearGroupsOverFiniteFields.not_isCommutative n K hn)

end SpecialLinearGroupAlgebrasOverFiniteFields.R006129
