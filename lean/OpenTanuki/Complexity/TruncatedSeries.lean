import OpenTanuki.Complexity.Construction
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Basic

/-! Straight-line programs for coefficients of products and quotients of power series.
When the constant coefficients are scalars, extending the program with all coefficients
through degree `d` costs at most `d.choose 2` multiplications. -/

namespace OpenTanuki.StraightLine.Program

open Finset

variable {F : Type*} [Field F] {n m : ℕ}

local notation "Pol" => MvPolynomial (Fin n) F

/-- Multiplying an available polynomial by a scalar preserves the span of the wire values. -/
theorem C_mul_mem_valueSpan (P : Program F n m) (c : F) {p : Pol} (hp : p ∈ P.valueSpan) :
    MvPolynomial.C c * p ∈ P.valueSpan := by
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq] using P.valueSpan.smul_mem c hp

/-- A program whose span contains one also has every scalar in its span. -/
theorem C_mem_valueSpan (P : Program F n m) (h : 1 ∈ P.valueSpan) (c : F) :
    MvPolynomial.C c ∈ P.valueSpan := by
  simpa only [mul_one] using P.C_mul_mem_valueSpan c h

private theorem coeff_mul_succ (a b : PowerSeries Pol) (s : ℕ) :
    PowerSeries.coeff (s + 1) (a * b) =
      PowerSeries.coeff 0 a * PowerSeries.coeff (s + 1) b +
      PowerSeries.coeff (s + 1) a * PowerSeries.coeff 0 b +
      ∑ i ∈ range s, PowerSeries.coeff (i + 1) a * PowerSeries.coeff (s - i) b := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i a * PowerSeries.coeff j b) (s + 1), sum_range_succ,
    sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.sub_zero, Nat.sub_self]
  ac_rfl

private theorem exists_coefficients (P : Program F n m) (f : ℕ → Pol) (d : ℕ)
    (h0 : f 0 ∈ P.valueSpan)
    (next : ∀ s < d, ∀ {l : ℕ} (Q : Program F n l), P.valueSpan ≤ Q.valueSpan →
      (∀ j ≤ s, f j ∈ Q.valueSpan) →
      ∃ (t : ℕ) (S : Program F n t), S.cost Costs.multiplicative ≤ Q.cost Costs.multiplicative + s ∧
        Q.valueSpan ≤ S.valueSpan ∧ f (s + 1) ∈ S.valueSpan) :
    ∃ (l : ℕ) (Q : Program F n l), Q.cost Costs.multiplicative ≤ P.cost Costs.multiplicative + d.choose 2 ∧
      P.valueSpan ≤ Q.valueSpan ∧ ∀ j ≤ d, f j ∈ Q.valueSpan := by
  induction d with
  | zero =>
    refine ⟨m, P, Nat.le_add_right _ _, le_rfl, fun j hj => ?_⟩
    rwa [Nat.eq_zero_of_le_zero hj]
  | succ d ih =>
    obtain ⟨l, Q, hc, hle, hf⟩ := ih (fun s hs => next s (hs.trans (Nat.lt_succ_self d)))
    obtain ⟨t, S, hc', hle', hnext⟩ := next d (Nat.lt_succ_self d) Q hle hf
    refine ⟨t, S, ?_, hle.trans hle', fun j hj => ?_⟩
    · rw [Nat.choose_succ_succ d 1, Nat.choose_one_right]
      change S.cost Costs.multiplicative ≤ P.cost Costs.multiplicative + (d + d.choose 2)
      omega
    · by_cases hd : j ≤ d
      · exact hle' (hf j hd)
      · have he : j = d + 1 := by omega
        rwa [he]

/-- If the truncated coefficients of two series are available, the truncated product can be
made available at a cost of at most `d.choose 2` multiplications. -/
theorem exists_series_mul (P : Program F n m) (a b : PowerSeries Pol) (d : ℕ)
    {a₀ b₀ : F} (ha₀ : PowerSeries.coeff 0 a = MvPolynomial.C a₀)
    (hb₀ : PowerSeries.coeff 0 b = MvPolynomial.C b₀)
    (ha : ∀ j ≤ d, PowerSeries.coeff j a ∈ P.valueSpan)
    (hb : ∀ j ≤ d, PowerSeries.coeff j b ∈ P.valueSpan) :
    ∃ (l : ℕ) (Q : Program F n l), Q.cost Costs.multiplicative ≤ P.cost Costs.multiplicative + d.choose 2 ∧
      P.valueSpan ≤ Q.valueSpan ∧ ∀ j ≤ d, PowerSeries.coeff j (a * b) ∈ Q.valueSpan := by
  refine exists_coefficients P (fun j => PowerSeries.coeff j (a * b)) d ?_ ?_
  · have hz : PowerSeries.coeff 0 (a * b) = PowerSeries.coeff 0 a * PowerSeries.coeff 0 b := by
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    rw [hz, ha₀]
    exact P.C_mul_mem_valueSpan a₀ (hb 0 (Nat.zero_le d))
  · intro s hs l Q hle _
    obtain ⟨t, S, hc, hle', hprod⟩ := Q.exists_products (range s)
      (fun i => PowerSeries.coeff (i + 1) a) (fun i => PowerSeries.coeff (s - i) b)
      (fun i hi => hle (ha _ (by have := mem_range.mp hi; omega)))
      (fun i _ => hle (hb _ (by omega)))
    refine ⟨t, S, by simpa only [card_range] using hc, hle', ?_⟩
    rw [coeff_mul_succ, ha₀, hb₀, mul_comm (PowerSeries.coeff (s + 1) a)]
    exact S.valueSpan.add_mem
      (S.valueSpan.add_mem (S.C_mul_mem_valueSpan a₀ (hle' (hle (hb _ (by omega)))))
        (S.C_mul_mem_valueSpan b₀ (hle' (hle (ha _ (by omega)))))) (S.valueSpan.sum_mem hprod)

/-- If the truncated numerator and denominator coefficients are available and the denominator
has nonzero scalar constant coefficient, the truncated quotient can be made available at a
cost of at most `d.choose 2` multiplications. -/
theorem exists_series_div (P : Program F n m) (a b q : PowerSeries Pol) (d : ℕ)
    (h : b * q = a) (h1 : 1 ∈ P.valueSpan) {b₀ q₀ : F}
    (hb₀ : PowerSeries.coeff 0 b = MvPolynomial.C b₀) (hb₀ne : b₀ ≠ 0)
    (hq₀ : PowerSeries.coeff 0 q = MvPolynomial.C q₀)
    (ha : ∀ j ≤ d, PowerSeries.coeff j a ∈ P.valueSpan)
    (hb : ∀ j ≤ d, PowerSeries.coeff j b ∈ P.valueSpan) :
    ∃ (l : ℕ) (Q : Program F n l), Q.cost Costs.multiplicative ≤ P.cost Costs.multiplicative + d.choose 2 ∧
      P.valueSpan ≤ Q.valueSpan ∧ ∀ j ≤ d, PowerSeries.coeff j q ∈ Q.valueSpan := by
  refine exists_coefficients P (fun j => PowerSeries.coeff j q) d ?_ ?_
  · rw [hq₀]
    exact P.C_mem_valueSpan h1 q₀
  · intro s hs l Q hle hq
    obtain ⟨t, S, hc, hle', hprod⟩ := Q.exists_products (range s)
      (fun i => PowerSeries.coeff (i + 1) b) (fun i => PowerSeries.coeff (s - i) q)
      (fun i hi => hle (hb _ (by have := mem_range.mp hi; omega)))
      (fun i _ => hq _ (Nat.sub_le _ _))
    refine ⟨t, S, by simpa only [card_range] using hc, hle', ?_⟩
    let sum := ∑ i ∈ range s, PowerSeries.coeff (i + 1) b * PowerSeries.coeff (s - i) q
    have hcoeff := congrArg (PowerSeries.coeff (s + 1)) h
    rw [coeff_mul_succ, hb₀, hq₀] at hcoeff
    have he : PowerSeries.coeff (s + 1) q = MvPolynomial.C b₀⁻¹ *
        (PowerSeries.coeff (s + 1) a - (MvPolynomial.C q₀ * PowerSeries.coeff (s + 1) b + sum)) := by
      rw [← hcoeff]
      change _ = _ * (_ + _ + sum - _)
      have hr : MvPolynomial.C b₀⁻¹ * MvPolynomial.C b₀ = (1 : Pol) := by
        rw [← map_mul, inv_mul_cancel₀ hb₀ne, map_one]
      calc
        _ = (MvPolynomial.C b₀⁻¹ * MvPolynomial.C b₀) * PowerSeries.coeff (s + 1) q := by rw [hr, one_mul]
        _ = _ := by ring
    rw [he]
    exact S.C_mul_mem_valueSpan _ (S.valueSpan.sub_mem (hle' (hle (ha _ (by omega))))
      (S.valueSpan.add_mem (S.C_mul_mem_valueSpan _ (hle' (hle (hb _ (by omega))))) (S.valueSpan.sum_mem hprod)))

end OpenTanuki.StraightLine.Program
