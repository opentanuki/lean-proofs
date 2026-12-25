import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ExtraspecialGroupAlgebras

/-! Over every field, the conjugation action `(e_g, e_h) ↦ e_(g h g⁻¹)` of `F[G]`, for the
extraspecial group `G` of order `p^(2n+1)` and either sign, has tensor rank at least `p^(2n+1)`.
Conjugation by the identity fixes every basis element, so the values of the action span the whole
algebra, which has dimension `p^(2n+1)`. -/

namespace ExtraspecialGroupAlgebras.R006014

open OpenTanuki Catalogue Module

/-- Over every field `F`, the conjugation action `(e_g, e_h) ↦ e_(g h g⁻¹)` of `F[G]` has tensor
rank at least `p^(2n+1)`. -/
theorem main (p n : ℕ) (minus : Bool) [NeZero p] (F : Type*) [Field F] :
    p ^ (2 * n + 1) ≤ bilinearRank (extraspecialPGroupAlgebraConjugationAction p n minus F) := by
  have hc : Nat.card (ExtraspecialGroups p n minus) = p ^ (2 * n + 1) :=
    (finrank_monoidAlgebra F (ExtraspecialGroups p n minus)).symm.trans
    (finrank_eq_of_basis (ExtraspecialGroupAlgebras.basis p n minus F))
  have h := card_le_bilinearRank_of_single_surjective F (fun g h => g * h * g⁻¹)
    (extraspecialPGroupAlgebraConjugationAction p n minus F)
      (fun g h => GroupTheory.conjAction_apply g h) 1
    (fun k => ⟨k, by simp only [one_mul, inv_one, mul_one]⟩)
  rw [hc] at h
  exact h

end ExtraspecialGroupAlgebras.R006014
