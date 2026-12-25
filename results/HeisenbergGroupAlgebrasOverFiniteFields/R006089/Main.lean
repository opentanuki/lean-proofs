import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.HeisenbergGroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.HeisenbergGroups
import Catalogue.Properties.Characters.HeisenbergGroups

/-! Over every nonzero commutative ring, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of
`R[H]`, for a finite field `K` with `q` elements, has tensor rank at most `q^(4n+2)`. One product
suffices for each of the `q^(4n+2)` pairs of basis elements. -/

namespace HeisenbergGroupAlgebrasOverFiniteFields.R006089

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `R[H]`, for a finite
field `K` with `q` elements, has tensor rank at most `q^(4n+2)`. -/
theorem main (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) (R : Type*)
    [CommRing R] [StrongRankCondition R] :
    bilinearRank (finiteHeisenbergGroupAlgebraGroupCommutator n K R) ≤ q ^ (4 * n + 2) := by
  have h := bilinearRank_le_finrank_mul_finrank (finiteHeisenbergGroupAlgebraGroupCommutator n K R)
  rw [finrank_monoidAlgebra, HeisenbergGroupsOverFiniteFields.natCard_eq n K hq] at h
  exact h.trans_eq (by ring)

end HeisenbergGroupAlgebrasOverFiniteFields.R006089
