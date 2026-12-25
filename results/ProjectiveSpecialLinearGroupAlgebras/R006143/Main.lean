import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ProjectiveSpecialLinearGroupAlgebras
import Catalogue.RankHelpers.ProjectiveSpecialLinearGroups
import Catalogue.RankHelpers.GroupCommutatorBound
import Catalogue.Properties.ProjectiveSpecialLinearGroups

/-! Over every field, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `F[PSL_(n+1)(q)]`,
for `n ≥ 1` and a finite field `K` with `q` elements, has tensor rank at least `2`. The group is not
abelian, so besides the identity `[1, 1] = 1` it has a commutator `[a, b] ≠ 1`, and the values `e_1`
and `e_[a,b]` of the map are linearly independent. -/

namespace ProjectiveSpecialLinearGroupAlgebras.R006143

open OpenTanuki Catalogue Module

/-- Over every field `F`, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of
`F[PSL_(n+1)(q)]`, for `n ≥ 1` and a finite field `K`, has tensor rank at least `2`. -/
theorem main (n : ℕ) (hn : 1 ≤ n) (K : Type*) [Field K] [Fintype K] (F : Type*) [Field F] :
    2 ≤ bilinearRank (projectiveSpecialLinearGroupAlgebraGroupCommutator n K F) := by
  exact two_le_bilinearRank_groupCommutatorMap F (ProjectiveSpecialLinearGroups n K)
    (fun h => ProjectiveSpecialLinearGroups.not_isNilpotentGroup n hn K
      (@CommGroup.isNilpotent _ _ h))

end ProjectiveSpecialLinearGroupAlgebras.R006143
