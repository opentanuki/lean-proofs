import OpenTanuki.FloatingPoint.Analysis
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Scales from norms

The error bounds of `OpenTanuki.FloatingPoint.Analysis` are stated with scales such as the norm of
an input. This module turns a hypothesis on a squared norm `N` into one on its square root, the
scale `√N`, supplies the annotations that state a lower bound or a value bound on an exact value,
and turns componentwise error bounds into a bound on the Euclidean norm of the error.
-/

namespace OpenTanuki.FloatingPoint

theorem two_zpow_sq {e E : ℤ} (hE : E = 2 * e) : ((2 : ℝ) ^ e) ^ 2 = (2 : ℝ) ^ E := by
  rw [← zpow_natCast, ← zpow_mul, hE]; congr 1; push_cast; ring

theorem two_zpow_le_sqrt {e E : ℤ} {N : ℝ} (hE : E = 2 * e) (h : (2 : ℝ) ^ E ≤ N) :
    (2 : ℝ) ^ e ≤ Real.sqrt N := by
  calc (2 : ℝ) ^ e = Real.sqrt (((2 : ℝ) ^ e) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by rw [two_zpow_sq hE]; exact h)

theorem sqrt_le_two_zpow {e E : ℤ} {N : ℝ} (hE : E = 2 * e) (h : N ≤ (2 : ℝ) ^ E) :
    Real.sqrt N ≤ (2 : ℝ) ^ e := by
  calc Real.sqrt N ≤ Real.sqrt (((2 : ℝ) ^ e) ^ 2) :=
        Real.sqrt_le_sqrt (by rw [two_zpow_sq hE]; exact h)
    _ = (2 : ℝ) ^ e := Real.sqrt_sq (by positivity)

/-- An annotation that states only a lower bound holds when the lower bound does. -/
theorem AnnHolds.of_lower {s : List ℝ} {a : Ann} {v : ℝ} {L : List ℤ} {lam : ℚ}
    (hv : a.value = none) (hl : a.lower = some (L, lam)) (h : lam * mono s L ≤ |v|) :
    AnnHolds s a v := by
  refine ⟨fun ν h' => ?_, fun L' lam' h' => ?_⟩
  · rw [hv] at h'; cases h'
  · rw [hl] at h'; cases h'; exact h

/-- An annotation that states only a value bound holds when the value bound does. -/
theorem AnnHolds.of_value {s : List ℝ} {a : Ann} {v : ℝ} {ν : ℚ} (hv : a.value = some ν)
    (hl : a.lower = none) (h : |v| ≤ ν * mono s a.vdeg) : AnnHolds s a v := by
  refine ⟨fun ν' h' => ?_, fun L' lam' h' => ?_⟩
  · rw [hv] at h'; cases h'; exact h
  · rw [hl] at h'; cases h'

/-- An annotation that states a value bound and a lower bound holds when both do. -/
theorem AnnHolds.of_both {s : List ℝ} {a : Ann} {v : ℝ} {ν : ℚ} {L : List ℤ} {lam : ℚ}
    (hv : a.value = some ν) (hl : a.lower = some (L, lam)) (h1 : |v| ≤ ν * mono s a.vdeg)
    (h2 : lam * mono s L ≤ |v|) : AnnHolds s a v := by
  refine ⟨fun ν' h' => ?_, fun L' lam' h' => ?_⟩
  · rw [hv] at h'; cases h'; exact h1
  · rw [hl] at h'; cases h'; exact h2

/-- Componentwise bounds `|e k| ≤ ρ * |c k| + κ * σ` give the bound
`√(∑ e k ^ 2) ≤ ρ * √(∑ c k ^ 2) + κ * σ * √d` on the Euclidean norm of the error. -/
theorem sqrt_sum_sq_le {d : ℕ} {e c : Fin d → ℝ} {ρ κ σ : ℝ} (hρ : 0 ≤ ρ) (hκσ : 0 ≤ κ * σ)
    (h : ∀ k, |e k| ≤ ρ * |c k| + κ * σ) :
    Real.sqrt (∑ k, e k ^ 2) ≤ ρ * Real.sqrt (∑ k, c k ^ 2) + κ * σ * Real.sqrt d := by
  set a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k => ρ * |c k|
  set b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ => κ * σ
  have hna : ‖a‖ = ρ * Real.sqrt (∑ k, c k ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp only [a, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hρ, mul_pow, sq_abs]
    rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq hρ]
  have hnb : ‖b‖ = κ * σ * Real.sqrt d := by
    rw [EuclideanSpace.norm_eq]
    simp only [b, Real.norm_eq_abs, abs_of_nonneg hκσ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm, Real.sqrt_mul (by positivity), Real.sqrt_sq hκσ, mul_comm]
  have hle : Real.sqrt (∑ k, e k ^ 2) ≤ ‖a + b‖ := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro k _
    have h1 : 0 ≤ ρ * |c k| + κ * σ := by positivity
    simp only [a, b, PiLp.add_apply, Real.norm_eq_abs, abs_of_nonneg h1]
    exact sq_le_sq' (by linarith [abs_le.1 (h k), abs_nonneg (e k)]) (le_trans (le_abs_self _) (h k))
  calc Real.sqrt (∑ k, e k ^ 2) ≤ ‖a + b‖ := hle
    _ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    _ = _ := by rw [hna, hnb]

end OpenTanuki.FloatingPoint
