import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.HeisenbergGroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.HeisenbergGroups
import Catalogue.Properties.Characters.HeisenbergGroups

/-! Over every field, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `F[H]`, for a
finite field `K` with `q` elements, has tensor rank at least `q`. The commutators are exactly the
`q` central elements `(0, 0, c)`, and the values of the map on pairs of basis elements are these `q`
basis elements, which are linearly independent. -/

namespace HeisenbergGroupAlgebrasOverFiniteFields.R006135

open OpenTanuki Catalogue Module

/-- Over every field `F`, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `F[H]`, for
`n ≥ 1` and a finite field `K` with `q` elements, has tensor rank at least `q`. -/
theorem main (n : ℕ) (hn : 1 ≤ n) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q)
    (F : Type*) [Field F] :
    q ≤ bilinearRank (finiteHeisenbergGroupAlgebraGroupCommutator n K F) := by
  classical
  rw [← HeisenbergGroupsOverFiniteFields.card_commutators n hn K hq]
  exact card_image_le_bilinearRank_of_single F (fun g h => g⁻¹ * h⁻¹ * g * h) _
    (fun g h => SimpleGroupAlgebras.groupCommutatorMap_single _ F g h)

end HeisenbergGroupAlgebrasOverFiniteFields.R006135
