import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ProjectiveSpecialLinearGroupAlgebras
import Catalogue.RankHelpers.ProjectiveSpecialLinearGroups
/-! Over every field, the conjugation action `(e_g, e_h) ↦ e_(g h g⁻¹)` of `F[PSL_(n+1)(q)]`, for a
finite field `K` with `q` elements, has tensor rank at least
`q^(n(n+1)/2) ∏_{i=1}^n (q^(i+1) - 1) / gcd(n + 1, q - 1)`. Conjugation by the identity fixes every
basis element, so the values of the action span the whole algebra, which has dimension
`q^(n(n+1)/2) ∏_{i=1}^n (q^(i+1) - 1) / gcd(n + 1, q - 1)`. -/

namespace ProjectiveSpecialLinearGroupAlgebras.R006138

open OpenTanuki Catalogue Module

/-- Over every field `F`, the conjugation action `(e_g, e_h) ↦ e_(g h g⁻¹)` of `F[PSL_(n+1)(q)]`,
for a finite field `K` with `q` elements, has tensor rank at least
`q^(n(n+1)/2) ∏_{i=1}^n (q^(i+1) - 1) / gcd(n + 1, q - 1)`. -/
theorem main (n : ℕ) (K : Type*) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) (F : Type*)
    [Field F] :
    (q ^ (n * (n + 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ (i + 1) - 1)) / Nat.gcd (n + 1) (q - 1) ≤
      bilinearRank (projectiveSpecialLinearGroupAlgebraConjugationAction n K F) := by
  have hc : Nat.card (ProjectiveSpecialLinearGroups n K) =
    (q ^ (n * (n + 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ (i + 1) - 1)) / Nat.gcd (n + 1) (q - 1) :=
    ProjectiveSpecialLinearGroups.natCard_eq n K hq
  have h := card_le_bilinearRank_of_single_surjective F (fun g h => g * h * g⁻¹)
    (projectiveSpecialLinearGroupAlgebraConjugationAction n K F)
      (fun g h => GroupTheory.conjAction_apply g h) 1
    (fun k => ⟨k, by simp only [one_mul, inv_one, mul_one]⟩)
  rw [hc] at h
  exact h

end ProjectiveSpecialLinearGroupAlgebras.R006138
