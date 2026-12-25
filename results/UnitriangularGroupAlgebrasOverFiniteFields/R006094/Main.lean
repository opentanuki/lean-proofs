import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.UnitriangularGroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.UnitriangularGroups
/-! Over every field, the conjugation action `(e_g, e_h) ↦ e_(g h g⁻¹)` of `F[UT_n(q)]`, for a
finite field `K` with `q` elements, has tensor rank at least `q^(n(n-1)/2)`. Conjugation by the
identity fixes every basis element, so the values of the action span the whole algebra, which has
dimension `q^(n(n-1)/2)`. -/

namespace UnitriangularGroupAlgebrasOverFiniteFields.R006094

open OpenTanuki Catalogue Module

/-- Over every field `F`, the conjugation action `(e_g, e_h) ↦ e_(g h g⁻¹)` of `F[UT_n(q)]`, for a
finite field `K` with `q` elements, has tensor rank at least `q^(n(n-1)/2)`. -/
theorem main (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) (F : Type*)
    [Field F] :
    q ^ (n * (n - 1) / 2) ≤ bilinearRank (finiteUnitriangularGroupAlgebraConjugationAction n K F) :=
      by
  have hc : Nat.card (UnitriangularGroupsOverFiniteFields n K) = q ^ (n * (n - 1) / 2) :=
    UnitriangularGroupsOverFiniteFields.natCard_eq n K hq
  have h := card_le_bilinearRank_of_single_surjective F (fun g h => g * h * g⁻¹)
    (finiteUnitriangularGroupAlgebraConjugationAction n K F)
      (fun g h => GroupTheory.conjAction_apply g h) 1
    (fun k => ⟨k, by simp only [one_mul, inv_one, mul_one]⟩)
  rw [hc] at h
  exact h

end UnitriangularGroupAlgebrasOverFiniteFields.R006094
