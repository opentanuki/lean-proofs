import Catalogue.EvenExteriorAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Catalogue.RankHelpers.NonassociativeBounds
import Mathlib.Algebra.BigOperators.Field

/-! The product `e_S e_T` of basis blades vanishes unless `S` and `T` are disjoint, so the tensor
rank, and so the border rank, is at most the number of pairs of disjoint subsets of even size of
`{1, …, n}`. Weighting the pairs of disjoint subsets by the signs `(-1)^|S|` and `(-1)^|T|` gives
the sums `(1 ± 1 ± 1)^n`, so that number is `(3^n + 2 + (-1)^n)/4`. -/

namespace EvenExteriorAlgebras.R003632
open OpenTanuki Catalogue

/-- `x &&& y = 0` exactly when no binary digit is set in both. -/
theorem land_eq_zero_iff (x y : ℕ) : x &&& y = 0 ↔ ∀ i, ¬(x.testBit i = true ∧ y.testBit i = true) := by
  constructor
  · intro h i hi
    have := Nat.testBit_and x y i
    rw [h, Nat.zero_testBit, hi.1, hi.2] at this
    exact absurd this (by decide)
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    have := h i
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

/-- Splitting off the lowest binary digit of `x &&& y = 0`. -/
theorem land_eq_zero_iff_div (x y : ℕ) :
    x &&& y = 0 ↔ (x / 2 &&& y / 2 = 0 ∧ ¬(x % 2 = 1 ∧ y % 2 = 1)) := by
  rw [land_eq_zero_iff, land_eq_zero_iff]
  constructor
  · intro h
    refine ⟨fun i hi => h (i + 1) ?_, fun hi => h 0 ?_⟩
    · rw [Nat.testBit_add_one, Nat.testBit_add_one]
      exact hi
    · rw [Nat.testBit_zero, Nat.testBit_zero]
      exact ⟨decide_eq_true hi.1, decide_eq_true hi.2⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases i with _ | i
    · rw [Nat.testBit_zero, Nat.testBit_zero] at hi
      exact h2 ⟨of_decide_eq_true hi.1, of_decide_eq_true hi.2⟩
    · rw [Nat.testBit_add_one, Nat.testBit_add_one] at hi
      exact h1 i hi

/-- The sign `(-1)^|S|` of the subset with binary digits `x` below `m`. -/
noncomputable def chi (m x : ℕ) : ℚ := (-1) ^ (Blade.parity m x).val

theorem chi_zero (x : ℕ) : chi 0 x = 1 := by
  simp [chi, Blade.parity]

theorem chi_two_mul (m x : ℕ) : chi (m + 1) (2 * x) = chi m x := by
  have h1 : (2 * x).testBit 0 = false := by
    rw [Nat.testBit_zero, decide_eq_false_iff_not]; omega
  have h2 : 2 * x / 2 = x := by omega
  rw [chi, chi, Blade.parity_succ, h1, h2]
  simp

theorem chi_two_mul_add_one (m x : ℕ) : chi (m + 1) (2 * x + 1) = -chi m x := by
  have h1 : (2 * x + 1).testBit 0 = true := by
    rw [Nat.testBit_zero, decide_eq_true_eq]; omega
  have h2 : (2 * x + 1) / 2 = x := by omega
  rw [chi, chi, Blade.parity_succ, h1, h2]
  simp only [↓reduceIte]
  generalize Blade.parity m x = t
  fin_cases t <;> decide

/-- The indicator of an even number of digits. -/
theorem ind_parity (m x : ℕ) :
    (if Blade.parity m x = 0 then (1 : ℚ) else 0) = (1 + chi m x) / 2 := by
  rw [chi]
  generalize Blade.parity m x = t
  have hlt : t.val < 2 := ZMod.val_lt t
  by_cases h : t.val = 0
  · rw [(ZMod.val_eq_zero t).mp h, ZMod.val_zero]
    norm_num
  · have h1 : t.val = 1 := by omega
    have ht : t ≠ 0 := fun e => h (by rw [e, ZMod.val_zero])
    rw [ite_eq_right ht, h1]
    norm_num

/-- `1` or the sign `chi`. -/
noncomputable def W (m : ℕ) (e : Bool) (x : ℕ) : ℚ := if e then chi m x else 1

/-- `1` or `-1`. -/
def sg (e : Bool) : ℚ := if e then -1 else 1

theorem W_two_mul (m : ℕ) (e : Bool) (x : ℕ) : W (m + 1) e (2 * x) = W m e x := by
  cases e <;> simp [W, chi_two_mul]

theorem W_two_mul_add_one (m : ℕ) (e : Bool) (x : ℕ) :
    W (m + 1) e (2 * x + 1) = sg e * W m e x := by
  cases e <;> simp [W, sg, chi_two_mul_add_one]

/-- The weighted count of pairs of disjoint subsets of `{0, …, m - 1}`. -/
noncomputable def G (m : ℕ) (e₁ e₂ : Bool) : ℚ :=
  ∑ x ∈ Finset.range (2 ^ m), ∑ y ∈ Finset.range (2 ^ m),
    if x &&& y = 0 then W m e₁ x * W m e₂ y else 0

theorem sum_range_two_mul (N : ℕ) (f : ℕ → ℚ) :
    ∑ x ∈ Finset.range (2 * N), f x = ∑ x ∈ Finset.range N, (f (2 * x) + f (2 * x + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem G_succ (m : ℕ) (e₁ e₂ : Bool) : G (m + 1) e₁ e₂ = (1 + sg e₁ + sg e₂) * G m e₁ e₂ := by
  simp only [G]
  rw [pow_succ', sum_range_two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_range_two_mul, sum_range_two_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e00 : (2 * x &&& 2 * y = 0) ↔ x &&& y = 0 := by
    rw [land_eq_zero_iff_div]; constructor
    · rintro ⟨h, -⟩; simpa using h
    · intro h; refine ⟨by simpa using h, by omega⟩
  have e01 : (2 * x &&& 2 * y + 1 = 0) ↔ x &&& y = 0 := by
    rw [land_eq_zero_iff_div]; constructor
    · rintro ⟨h, -⟩; simpa [show (2 * y + 1) / 2 = y by omega] using h
    · intro h; refine ⟨by simpa [show (2 * y + 1) / 2 = y by omega] using h, by omega⟩
  have e10 : (2 * x + 1 &&& 2 * y = 0) ↔ x &&& y = 0 := by
    rw [land_eq_zero_iff_div]; constructor
    · rintro ⟨h, -⟩; simpa [show (2 * x + 1) / 2 = x by omega] using h
    · intro h; refine ⟨by simpa [show (2 * x + 1) / 2 = x by omega] using h, by omega⟩
  have e11 : ¬(2 * x + 1 &&& 2 * y + 1 = 0) := by
    rw [land_eq_zero_iff_div]; omega
  simp only [e00, e01, e10, e11, W_two_mul, W_two_mul_add_one, ite_false]
  split_ifs <;> ring

theorem G_eq (m : ℕ) (e₁ e₂ : Bool) : G m e₁ e₂ = (1 + sg e₁ + sg e₂) ^ m := by
  induction m with
  | zero => cases e₁ <;> cases e₂ <;> simp [G, W, chi_zero, sg]
  | succ m ih => rw [G_succ, ih, pow_succ]; ring

/-- The pairs of disjoint subsets of even size of `{0, …, n - 1}` number
`(3^n + 2 + (-1)^n)/4`. -/
theorem count_even_pairs (n : ℕ) :
    (∑ x ∈ Finset.range (2 ^ n), ∑ y ∈ Finset.range (2 ^ n),
      if x &&& y = 0 ∧ Blade.parity n x = 0 ∧ Blade.parity n y = 0 then (1 : ℚ) else 0) =
      ((3 : ℚ) ^ n + 2 + (-1) ^ n) / 4 := by
  have h : ∀ x y, (if x &&& y = 0 ∧ Blade.parity n x = 0 ∧ Blade.parity n y = 0 then (1 : ℚ)
      else 0) = ((if x &&& y = 0 then W n false x * W n false y else 0) +
        (if x &&& y = 0 then W n true x * W n false y else 0) +
        (if x &&& y = 0 then W n false x * W n true y else 0) +
        (if x &&& y = 0 then W n true x * W n true y else 0)) / 4 := by
    intro x y
    have hx := ind_parity n x
    have hy := ind_parity n y
    by_cases h0 : x &&& y = 0
    · have cx : chi n x = 2 * (if Blade.parity n x = 0 then 1 else 0) - 1 := by linarith
      have cy : chi n y = 2 * (if Blade.parity n y = 0 then 1 else 0) - 1 := by linarith
      simp only [h0, true_and, ↓reduceIte, W, Bool.false_eq_true, cx, cy]
      by_cases px : Blade.parity n x = 0 <;> by_cases py : Blade.parity n y = 0 <;>
        simp only [px, py, ↓reduceIte, and_true, and_false] <;> norm_num
    · simp [h0]
  have key : (∑ x ∈ Finset.range (2 ^ n), ∑ y ∈ Finset.range (2 ^ n),
      if x &&& y = 0 ∧ Blade.parity n x = 0 ∧ Blade.parity n y = 0 then (1 : ℚ) else 0) =
      (G n false false + G n true false + G n false true + G n true true) / 4 := by
    simp only [G, ← Finset.sum_add_distrib, Finset.sum_div, h]
  rw [key, G_eq, G_eq, G_eq, G_eq]
  simp only [sg, Bool.false_eq_true, ↓reduceIte]
  ring_nf

/-- The basis blades of even grade, indexed by `Fin (2^(n-1))`, are the integers below `2^n` with
an even number of binary digits. -/
theorem sum_even (n : ℕ) (g : ℕ → ℚ) :
    ∑ a : Fin (2 ^ (n - 1)), g (Blade.even n a) =
      ∑ x ∈ Finset.range (2 ^ n), if Blade.parity n x = 0 then g x else 0 := by
  rw [← Finset.sum_filter]
  have himg : (Finset.range (2 ^ n)).filter (fun x => Blade.parity n x = 0) =
      Finset.univ.image (fun a : Fin (2 ^ (n - 1)) => Blade.even n a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hp⟩
      exact ⟨⟨x / 2, Blade.div_two_lt hx⟩, Blade.even_div_two_of_parity hx hp⟩
    · rintro ⟨a, rfl⟩
      exact ⟨Blade.even_lt a.2, Blade.parity_even a.2⟩
  rw [himg, Finset.sum_image]
  intro a _ b _ h
  exact Fin.ext (Blade.even_injective h)

/-- The pairs of basis blades of even grade with disjoint supports number
`(3^n + 2 + (-1)^n)/4`. -/
theorem card_S (n : ℕ) :
    (((Finset.univ.filter fun ab : Fin (2 ^ (n - 1)) × Fin (2 ^ (n - 1)) =>
      Blade.even n ab.1 &&& Blade.even n ab.2 = 0).card : ℕ) : ℚ) =
      ((3 : ℚ) ^ n + 2 + (-1) ^ n) / 4 := by
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← count_even_pairs n]
  have h1 : ∀ x : ℕ, (∑ b : Fin (2 ^ (n - 1)), if x &&& Blade.even n b = 0 then (1 : ℚ) else 0) =
      ∑ y ∈ Finset.range (2 ^ n), if Blade.parity n y = 0 then
        (if x &&& y = 0 then (1 : ℚ) else 0) else 0 :=
    fun x => sum_even n (fun y => if x &&& y = 0 then (1 : ℚ) else 0)
  have h2 := sum_even n (fun x => ∑ b : Fin (2 ^ (n - 1)),
    if x &&& Blade.even n b = 0 then (1 : ℚ) else 0)
  rw [h2]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h1]
  split_ifs with hx
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : Blade.parity n y = 0 <;> by_cases h0 : x &&& y = 0 <;> simp [hx, hy, h0]
  · symm
    exact Finset.sum_eq_zero fun y _ => by simp [hx]

theorem main (n : ℕ) (h_n : 4 ≤ n) :
    ((OpenTanuki.bilinearBorderRank (Catalogue.evenExteriorProduct n ℂ) : ℕ) : ℚ) ≤ (((((3 : ℚ) ^ n) + (2 : ℚ)) + ((-(1 : ℚ)) ^ n)) / (4 : ℚ)) := by
  have _ := h_n
  have h1 := tensorRank_le_card_support_pairs (EvenExteriorAlgebras.tensor n ℂ)
    (Finset.univ.filter fun ab : Fin (2 ^ (n - 1)) × Fin (2 ^ (n - 1)) =>
      Blade.even n ab.1 &&& Blade.even n ab.2 = 0) (by
      intro i j hij o
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      simp only [EvenExteriorAlgebras.tensor]
      rw [ite_eq_right (fun h => hij h.1)])
  have h2 : bilinearRank (evenExteriorProduct n ℂ) = tensorRank (EvenExteriorAlgebras.tensor n ℂ) :=
    Phase1.algebraRank_structAlg _
  have h4 : ((bilinearBorderRank (evenExteriorProduct n ℂ) : ℕ) : ℚ) ≤
      ((bilinearRank (evenExteriorProduct n ℂ) : ℕ) : ℚ) := by
    exact_mod_cast bilinearBorderRank_le_bilinearRank (evenExteriorProduct n ℂ)
  rw [h2] at h4
  have h3 : ((tensorRank (EvenExteriorAlgebras.tensor n ℂ) : ℕ) : ℚ) ≤
      (((Finset.univ.filter fun ab : Fin (2 ^ (n - 1)) × Fin (2 ^ (n - 1)) =>
        Blade.even n ab.1 &&& Blade.even n ab.2 = 0).card : ℕ) : ℚ) := by exact_mod_cast h1
  rw [card_S] at h3
  linarith

end EvenExteriorAlgebras.R003632