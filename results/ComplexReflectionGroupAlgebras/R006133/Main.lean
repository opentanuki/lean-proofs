import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ComplexReflectionGroupAlgebras
import Catalogue.RankHelpers.ComplexReflectionGroups
import Catalogue.RankHelpers.GroupCommutatorBound
import Catalogue.Properties.ComplexReflectionGroups

/-! Over every field, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `F[G(m, p, n)]`,
for `p ∣ m` and `n ≥ 3`, has tensor rank at least `2`. The group is not abelian, so besides the
identity `[1, 1] = 1` it has a commutator `[a, b] ≠ 1`, and the values `e_1` and `e_[a,b]` of the
map are linearly independent. -/

namespace ComplexReflectionGroupAlgebras.R006133

open OpenTanuki Catalogue Module

/-- Over every field `F`, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of
`F[G(m, p, n)]`, for `p ∣ m` and `n ≥ 3`, has tensor rank at least `2`. -/
theorem main (m p n : ℕ) [NeZero m] [Fact (p ∣ m)] (hn : 3 ≤ n) (F : Type*) [Field F] :
    2 ≤ bilinearRank (complexReflectionGroupAlgebraGroupCommutator m p n F) := by
  exact two_le_bilinearRank_groupCommutatorMap F (ComplexReflectionGroups m p n)
    (ComplexReflectionGroups.not_isCommutative m p n hn)

end ComplexReflectionGroupAlgebras.R006133
