import Catalogue.MendelianGameticAlgebras
import Mathlib.Basic.Real.Basic
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.Gametic
import Mathlib.Algebra.BigOperators.Field

/-! The Mendelian gametic algebra with `n ≥ 2` alleles has border rank `n` over `ℝ`. In the basis
`f₁ = e₁`, `f_k = e_k - e₁` its products are `f₁ f₁ = f₁`, `f₁ f_k = f_k f₁ = f_k / 2` and
`f_k f_l = 0`, and the family with `f_k f_k = t (f_k - f₁) / 2` added for `k ≥ 2` has the
decomposition `∑ k, (f₁ + t f_k) ⊗ (f₁ + t f_k) ⊗ f_k / (2 t) + f₁ ⊗ f₁ ⊗ (f₁ - ∑ k, f_k / (2 t))`
with `n` terms for every `n`. The first flattening has a diagonal minor of size `n`. -/

namespace MendelianGameticAlgebras.R004572
open OpenTanuki Catalogue Polynomial Gametic

/-- Summing an indicator of `i` against `d_k`. -/
theorem sum_succ_ite (m : ℕ) (i o : Fin (m + 1)) :
    ∑ k : Fin m, (if i = k.succ then (1 : FractionRing ℝ[X]) else 0) *
      ((if o = k.succ then 1 else 0) - (if o = 0 then 1 else 0)) =
      if i = 0 then 0 else (if o = i then 1 else 0) - (if o = 0 then 1 else 0) := by
  cases i using Fin.cases with
  | zero => simp [(Fin.succ_ne_zero _).symm]
  | succ i' => simp [Fin.succ_inj, Fin.succ_ne_zero]

/-- The identity of the degeneration, for every number of alleles. -/
theorem identity (m : ℕ) (i j o : Fin (m + 1)) :
    algebraMap ℝ[X] (FractionRing ℝ[X]) (family m i j o) =
      ∑ t, (decomposition m t).1 i * (decomposition m t).1 j * (decomposition m t).2 o := by
  have hX := tR_ne_zero
  simp only [Fin.sum_univ_castSucc, decomposition_last, decomposition_castSucc]
  set d : Fin m → FractionRing ℝ[X] := fun k =>
    (if o = k.succ then 1 else 0) - (if o = 0 then 1 else 0) with hd
  set a : Fin m → FractionRing ℝ[X] := fun k => if i = k.succ then 1 else 0 with ha
  set b : Fin m → FractionRing ℝ[X] := fun k => if j = k.succ then 1 else 0 with hb
  have key : ∀ k : Fin m, (1 + tR * a k) * (1 + tR * b k) * (d k / (2 * tR)) =
      d k / (2 * tR) + a k * d k / 2 + b k * d k / 2 +
        tR * ((if i = j then 1 else 0) * (a k * d k)) / 2 := by
    intro k
    have hab : a k * b k * d k = (if i = j then 1 else 0) * (a k * d k) := by
      simp only [ha, hb]
      split_ifs <;> simp_all
    rw [← hab]
    field_simp
    ring
  have hA : ∑ k, a k * d k = if i = 0 then 0 else (if o = i then 1 else 0) - (if o = 0 then 1 else 0) :=
    sum_succ_ite m i o
  have hB : ∑ k, b k * d k = if j = 0 then 0 else (if o = j then 1 else 0) - (if o = 0 then 1 else 0) :=
    sum_succ_ite m j o
  change _ = ∑ k : Fin m, (1 + tR * a k) * (1 + tR * b k) * (d k / (2 * tR)) +
      1 * 1 * ((if o = 0 then 1 else 0) - ∑ k : Fin m, d k / (2 * tR))
  rw [Finset.sum_congr rfl fun k _ => key k]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hA, hB]
  simp only [family, Tensor.gametic, map_add, map_mul, algebraMap_X_eq, algebraMap_C_eq]
  generalize (∑ i, d i) / (2 * tR) = S
  simp only [map_div₀, map_add, map_sub, map_one, map_zero, apply_ite (algebraMap ℝ _), map_ofNat]
  rcases eq_or_ne i 0 with hi | hi <;> rcases eq_or_ne j 0 with hj | hj
  · subst hi hj
    simp
  · subst hi
    simp [hj, hj.symm]
    ring
  · subst hj
    simp [hi]
    ring
  · by_cases hij : i = j
    · subst hij
      simp [hi]
      ring
    · simp [hi, hj, hij]
      ring

theorem main (n : ℕ) [Invertible (2 : ℝ)] (h_n : 2 ≤ n) :
    OpenTanuki.bilinearBorderRank (Catalogue.mendelianGameticMultiplication n ℝ) = (n) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  apply le_antisymm
  · exact (Tensor.gametic_hasPolynomialDegeneration_of (m + 1) (identity (m + 1))).borderRank_le
  · exact Tensor.le_borderRank_gametic (F := ℝ) two_ne_zero m

end MendelianGameticAlgebras.R004572