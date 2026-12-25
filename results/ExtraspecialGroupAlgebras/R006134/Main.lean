import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ExtraspecialGroupAlgebras
import Catalogue.RankHelpers.GroupCommutatorBound
import Catalogue.Properties.ExtraspecialGroups

/-! Over every field, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `F[G]`, for a prime
`p` and `n ≥ 1`, has tensor rank at least `2`. The group is not abelian, so besides the identity
`[1, 1] = 1` it has a commutator `[a, b] ≠ 1`, and the values `e_1` and `e_[a,b]` of the map are
linearly independent. -/

namespace ExtraspecialGroupAlgebras.R006134

open OpenTanuki Catalogue Module

/-- Over every field `F`, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `F[G]`, for a
prime `p` and `n ≥ 1`, has tensor rank at least `2`. -/
theorem main (p n : ℕ) (minus : Bool) [Fact p.Prime] [NeZero p] (hn : 1 ≤ n) (F : Type*) [Field F] :
    2 ≤ bilinearRank (extraspecialPGroupAlgebraGroupCommutator p n minus F) := by
  exact two_le_bilinearRank_groupCommutatorMap F (ExtraspecialGroups p n minus)
    (ExtraspecialGroups.not_isCommutative p n minus hn)

end ExtraspecialGroupAlgebras.R006134
