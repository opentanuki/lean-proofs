import Catalogue.PartitionAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import OpenTanuki.Bilinear.NaiveBounds
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Field

/-! The diagrams on `n` strands are the restricted growth strings of length `2n`; counting them by
the choice of each entry among the old blocks or a new block gives the recurrence
`L(k + 1, m) = m L(k, m) + L(k, m + 1)`, which the sums `∑_{t ≤ k} Δ^t[x^k](m)/t!` also satisfy, so the
dimension is the Stirling double sum for `B(2n)`. One product for each pair of basis diagrams gives
a quadratic algorithm with `B(2n)^2` products. -/

namespace PartitionAlgebras.R022828
open OpenTanuki Catalogue Finset Module

/-- The number of restricted growth strings of length `k` that continue a string with `m`
blocks. -/
def L (k m : ℕ) : ℕ := (PartitionAlgebras.rgsAux k m).length

theorem L_zero (m : ℕ) : L 0 m = 1 := rfl

/-- The first entry is one of the `m` old blocks or the new block `m`. -/
theorem L_succ (k m : ℕ) : L (k + 1) m = m * L k m + L k (m + 1) := by
  unfold L
  rw [PartitionAlgebras.rgsAux, List.length_flatMap, List.range_succ, List.map_append,
    List.sum_append]
  simp only [List.length_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [max_eq_right (Nat.le_succ m)]
  congr 1
  have h1 : (List.range m).map (fun v => (PartitionAlgebras.rgsAux k (max m (v + 1))).length) =
      (List.range m).map (fun _ => (PartitionAlgebras.rgsAux k m).length) :=
    List.map_congr_left (fun v hv => by rw [max_eq_left (List.mem_range.mp hv)])
  rw [h1, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]

/-- The `t`-th forward difference of `x ↦ x^k` at `m`:
`∑_{j ≤ t} (-1)^(t-j) binom(t, j) (m + j)^k`. -/
def D (t k m : ℕ) : ℚ :=
  ∑ j ∈ range (t + 1), (-1 : ℚ) ^ (t - j) * (t.choose j : ℚ) * ((m : ℚ) + j) ^ k

/-- The same sum with an extra factor `j`. -/
def E (t k m : ℕ) : ℚ :=
  ∑ j ∈ range (t + 1), (-1 : ℚ) ^ (t - j) * (t.choose j : ℚ) * (j : ℚ) * ((m : ℚ) + j) ^ k

/-- `∑_{t ≤ T} Δ^t[x^k](m) / t!`. -/
def Φ (T k m : ℕ) : ℚ := ∑ t ∈ range (T + 1), D t k m / (t.factorial : ℚ)

/-- The `t`-th forward difference of a polynomial of degree `k < t` vanishes. -/
theorem D_eq_zero {t k : ℕ} (h : k < t) (m : ℕ) : D t k m = 0 := by
  have h1 := fwdDiff_iter_eq_sum_shift (1 : ℚ) (fun r : ℚ => r ^ k) t (m : ℚ)
  rw [fwdDiff_iter_pow_eq_zero_of_lt h, Pi.zero_apply, eq_comm] at h1
  unfold D
  rw [← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [zsmul_eq_mul, nsmul_eq_mul]

theorem D_succ_pow (t k m : ℕ) : D t (k + 1) m = m * D t k m + E t k m := by
  unfold D E
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem E_zero (k m : ℕ) : E 0 k m = 0 := by
  simp [E]

theorem E_succ (t k m : ℕ) : E (t + 1) k m = ((t : ℚ) + 1) * D t k (m + 1) := by
  unfold E D
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : ((t + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) = ((t : ℚ) + 1) * (t.choose j : ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq t j).symm
  rw [show t + 1 - (j + 1) = t - j by omega]
  push_cast
  linear_combination ((-1 : ℚ) ^ (t - j) * ((m : ℚ) + (j + 1)) ^ k) * hc

theorem Φ_succ (T k m : ℕ) : Φ (T + 1) (k + 1) m = m * Φ (T + 1) k m + Φ T k (m + 1) := by
  unfold Φ
  simp only [D_succ_pow, add_div, Finset.sum_add_distrib, Finset.mul_sum, mul_div_assoc]
  congr 1
  rw [Finset.sum_range_succ', E_zero, zero_div, add_zero]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [E_succ, Nat.factorial_succ, Nat.cast_mul]
  have h1 : (t.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((t + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at h2 ⊢
  field_simp

theorem Φ_raise {T k : ℕ} (h : k ≤ T) (m : ℕ) : Φ (T + 1) k m = Φ T k m := by
  unfold Φ
  rw [Finset.sum_range_succ, D_eq_zero (by omega), zero_div, add_zero]

theorem L_eq : ∀ k m, (L k m : ℚ) = Φ k k m
  | 0, m => by simp [L_zero, Φ, D]
  | k + 1, m => by
    rw [L_succ, Nat.cast_add, Nat.cast_mul, L_eq k m, L_eq k (m + 1), Φ_succ, Φ_raise (le_refl k)]

/-- The number of partition diagrams on `n` strands is the Stirling double sum for `B(2n)`. -/
theorem card_diagrams (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 (2 * n), (∑ j ∈ Finset.Icc 0 k, ((((-(1 : ℚ)) ^ (k - j)) *
      ((j : ℚ) ^ (2 * n))) / (((Nat.factorial j : ℕ) : ℚ) * ((Nat.factorial (k - j) : ℕ) : ℚ))))) =
      ((PartitionAlgebras.diagrams n).length : ℚ) := by
  change _ = (L (2 * n) 0 : ℚ)
  rw [L_eq, Φ, ← Nat.range_succ_eq_Icc_zero]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [D, Finset.sum_div, ← Nat.range_succ_eq_Icc_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.cast_choose ℚ hjt]
  have h1 : (j.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((t - j).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (t.factorial : ℚ) ≠ 0 := by positivity
  simp only [Nat.cast_zero, zero_add]
  field_simp

theorem main (n : ℕ) (F : Type) [Field F] (δ : F) :
    ((OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.partitionAlgebraMultiplication n F δ)) : ℕ) : ℚ) ≤ ((∑ k ∈ Finset.Icc 0 (2 * n), (∑ j ∈ Finset.Icc 0 k, ((((-(1 : ℚ)) ^ (k - j)) * ((j : ℚ) ^ (2 * n))) / (((Nat.factorial j : ℕ) : ℚ) * ((Nat.factorial (k - j) : ℕ) : ℚ))))) ^ 2) := by
  have h := bilinearRank_le_finrank_mul_finrank (partitionAlgebraMultiplication n F δ)
  rw [finrank_eq_of_basis (PartitionAlgebras.basis n F δ)] at h
  have hq := quadraticComplexity_bilinearPolynomials_le_bilinearRank
    (partitionAlgebraMultiplication n F δ)
  rw [card_diagrams n]
  exact_mod_cast hq.trans (h.trans_eq (sq _).symm)

end PartitionAlgebras.R022828