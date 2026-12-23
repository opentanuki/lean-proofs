import OpenTanuki.Catalogue.SignedPattern
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program multiplies two elements of
`ℂ[x₁, …, x_r]/(x₁, …, x_r)²` with at most `3 r + 1` operations: the constant term of the product
takes one product, and each coefficient of `x_k` takes two products and one addition. -/

namespace TotalDegreeTruncatedPolynomialAlgebras.R003786

open OpenTanuki StraightLine Finset

private theorem signSupport_truncLinearSigns_zero (r : ℕ) :
    signSupport (truncLinearSigns r) 0 = {((0 : Fin (r + 1)), (0 : Fin (r + 1)))} := by
  ext ⟨i, j⟩
  rw [signSupport, Finset.mem_filter, Finset.mem_singleton, truncLinearSigns]
  split_ifs with h
  · simp only [Option.isSome_some, Finset.mem_univ, true_and, true_iff]
    rcases h with ⟨hi, hj⟩ | ⟨hj, hi, hi'⟩
    · exact Prod.ext (Fin.ext hi) hj
    · exact absurd (congrArg Fin.val hi) hi'
  · simp only [Option.isSome_none, Bool.false_eq_true, and_false, false_iff]
    intro he
    simp only [Prod.mk.injEq] at he
    exact h (Or.inl ⟨congrArg Fin.val he.1, he.2⟩)

private theorem signSupport_truncLinearSigns_succ (r : ℕ) (k : Fin r) :
    signSupport (truncLinearSigns r) k.succ = {(0, k.succ), (k.succ, 0)} := by
  ext ⟨i, j⟩
  rw [signSupport, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, truncLinearSigns]
  split_ifs with h
  · simp only [Option.isSome_some, Finset.mem_univ, true_and, true_iff, Prod.mk.injEq]
    rcases h with ⟨hi, hj⟩ | ⟨hj, hi, -⟩
    · exact Or.inl ⟨Fin.ext hi, hj⟩
    · exact Or.inr ⟨hi, Fin.ext hj⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, and_false, false_iff, Prod.mk.injEq]
    rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · exact h (Or.inl ⟨congrArg Fin.val hi, hj⟩)
    · subst hi
      exact h (Or.inr ⟨congrArg Fin.val hj, rfl, fun h0 => Fin.succ_ne_zero k (Fin.ext h0)⟩)

/-- The expansion of every output costs `3 r + 1` operations in all. -/
theorem signCost_truncLinearSigns (r : ℕ) : signCost (truncLinearSigns r) = 3 * r + 1 := by
  rw [signCost, Fin.sum_univ_succ, signSupport_truncLinearSigns_zero]
  simp only [signSupport_truncLinearSigns_succ]
  have hne (k : Fin r) : ((0 : Fin (r + 1)), k.succ) ≠ (k.succ, 0) := by
    simp only [ne_eq, Prod.mk.injEq, not_and]
    exact fun h => absurd h.symm (Fin.succ_ne_zero k)
  simp only [Finset.card_singleton, Finset.card_pair (hne _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  omega

/-- Over the complex numbers, the total complexity of the multiplication of
`ℂ[x₁, …, x_r]/(x₁, …, x_r)²` is at most `3 r + 1` for every `r`. -/
theorem main (r : ℕ) :
    totalComplexity (Tensor.ofSigns (truncLinearSigns r) : Tensor _ _ _ ℂ).bilinearPolynomial ≤
      3 * r + 1 :=
  totalComplexity_ofSigns_le _ (fun o _ => ⟨(0, o), by simp [truncLinearSigns]⟩) _
    (signCost_truncLinearSigns r).le

end TotalDegreeTruncatedPolynomialAlgebras.R003786
