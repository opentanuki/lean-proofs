import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ComplexReflectionGroupAlgebras
import Catalogue.RankHelpers.ComplexReflectionGroups
/-! Over every field, the conjugation action `(e_g, e_h) ↦ e_(g h g⁻¹)` of `F[G(m, p, n)]`, for the
complex reflection group `G(m, p, n)` with `p ∣ m` and `n ≥ 1`, has tensor rank at least `m^n n!/p`.
Conjugation by the identity fixes every basis element, so the values of the action span the whole
algebra, which has dimension `m^n n!/p`. -/

namespace ComplexReflectionGroupAlgebras.R006112

open OpenTanuki Catalogue Module

/-- Over every field `F`, the conjugation action `(e_g, e_h) ↦ e_(g h g⁻¹)` of `F[G(m, p, n)]`, for
`p ∣ m` and `n ≥ 1`, has tensor rank at least `m^n n!/p`. -/
theorem main (m p n : ℕ) [NeZero m] [Fact (p ∣ m)] (hn : 1 ≤ n) (F : Type*) [Field F] :
    m ^ n * n.factorial / p ≤
      bilinearRank (complexReflectionGroupAlgebraConjugationAction m p n F) := by
  have hc : Nat.card (ComplexReflectionGroups m p n) = m ^ n * n.factorial / p :=
    ComplexReflectionGroups.natCard_eq m p n hn
  have h := card_le_bilinearRank_of_single_surjective F (fun g h => g * h * g⁻¹)
    (complexReflectionGroupAlgebraConjugationAction m p n F)
      (fun g h => GroupTheory.conjAction_apply g h) 1
    (fun k => ⟨k, by simp only [one_mul, inv_one, mul_one]⟩)
  rw [hc] at h
  exact h

end ComplexReflectionGroupAlgebras.R006112
