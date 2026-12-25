import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.HeisenbergGroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.HeisenbergGroups
import Catalogue.Properties.Characters.HeisenbergGroups

/-! Over every field, the conjugation action `(e_g, e_h) ↦ e_(g h g⁻¹)` of `F[H]`, for a finite
field `K` with `q` elements, has tensor rank at least `q^(2n+1)`. Conjugation by the identity fixes
every basis element, so the values of the action span the whole algebra, which has dimension
`q^(2n+1)`. -/

namespace HeisenbergGroupAlgebrasOverFiniteFields.R006086

open OpenTanuki Catalogue Module

/-- Over every field `F`, the conjugation action `(e_g, e_h) ↦ e_(g h g⁻¹)` of `F[H]`, for a finite
field `K` with `q` elements, has tensor rank at least `q^(2n+1)`. -/
theorem main (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) (F : Type*)
    [Field F] :
    q ^ (2 * n + 1) ≤ bilinearRank (finiteHeisenbergGroupAlgebraConjugationAction n K F) := by
  have hc : Nat.card (HeisenbergGroupsOverFiniteFields n K) = q ^ (2 * n + 1) :=
    HeisenbergGroupsOverFiniteFields.natCard_eq n K hq
  have h := card_le_bilinearRank_of_single_surjective F (fun g h => g * h * g⁻¹)
    (finiteHeisenbergGroupAlgebraConjugationAction n K F)
      (fun g h => GroupTheory.conjAction_apply g h) 1
    (fun k => ⟨k, by simp only [one_mul, inv_one, mul_one]⟩)
  rw [hc] at h
  exact h

end HeisenbergGroupAlgebrasOverFiniteFields.R006086
