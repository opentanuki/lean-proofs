import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.AlternatingGroupAlgebras

/-! Over every field, the conjugation action `(e_g, e_h) ↦ e_(g h g⁻¹)` of `F[A_n]`, for the
alternating group `A_n` on `n ≥ 2` letters, has tensor rank at least `n!/2`. Conjugation by the
identity fixes every basis element, so the values of the action span the whole algebra, which has
dimension `n!/2`. -/

namespace AlternatingGroupAlgebras.R006002

open OpenTanuki Catalogue Module

/-- Over every field `F`, the conjugation action `(e_g, e_h) ↦ e_(g h g⁻¹)` of `F[A_n]`, for
`n ≥ 2`, has tensor rank at least `n!/2`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] :
    n.factorial / 2 ≤ bilinearRank (alternatingGroupAlgebraConjugationAction n F) := by
  have hc : Nat.card (AlternatingGroups n) = n.factorial / 2 :=
    (finrank_monoidAlgebra F (AlternatingGroups n)).symm.trans
    (finrank_eq_of_basis (AlternatingGroupAlgebras.basis n hn F))
  have h := card_le_bilinearRank_of_single_surjective F (fun g h => g * h * g⁻¹)
    (alternatingGroupAlgebraConjugationAction n F) (fun g h => GroupTheory.conjAction_apply g h) 1
    (fun k => ⟨k, by simp only [one_mul, inv_one, mul_one]⟩)
  rw [hc] at h
  exact h

end AlternatingGroupAlgebras.R006002
