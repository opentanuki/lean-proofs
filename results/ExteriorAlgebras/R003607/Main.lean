import Catalogue.ExteriorAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Bilinear.NaiveBounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Bitwise
import OpenTanuki.Bilinear.Quantities

/-! Border rank is at most tensor rank, so the following bound on the tensor rank bounds the border rank. Over the complex numbers, multiplication in the exterior algebra `Λ(ℂ^n)` has tensor rank at most `3^n`.
In the basis `e_S` the product `e_S e_T` vanishes unless `S` and `T` are disjoint, and there are `3^n` ordered
pairs of disjoint subsets of `{1, …, n}`: each element lies in `S`, in `T`, or in neither. One product per such
pair suffices. -/

namespace ExteriorAlgebras.R003607
open OpenTanuki OpenTanuki.Phase1 Catalogue Finset

/-- Appending the bits `x, y < 2` to `u, v` commutes with the bitwise and. -/
theorem land_add_two_mul (x y u v : ℕ) (hx : x < 2) (hy : y < 2) :
    (x + 2 * u) &&& (y + 2 * v) = (x &&& y) + 2 * (u &&& v) := by
  have key := Nat.land_bit (decide (x = 1)) u (decide (y = 1)) v
  simp only [Nat.bit_val] at key
  rw [add_comm x, add_comm y, add_comm (x &&& y)]
  interval_cases x <;> interval_cases y <;> simpa using key

/-- A sum over the numbers below `2 M` splits into the even and the odd ones. -/
theorem sum_range_two_mul (M : ℕ) (h : ℕ → ℕ) :
    ∑ a ∈ range (2 * M), h a = ∑ a ∈ range M, (h (0 + 2 * a) + h (1 + 2 * a)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring_nf

/-- The number of pairs of numbers below `2^n` without a common binary digit is `3^n`. -/
theorem count (n : ℕ) :
    ∑ a ∈ range (2 ^ n), ∑ b ∈ range (2 ^ n), (if a &&& b = 0 then 1 else 0) = 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', sum_range_two_mul]
    have hs : ∀ a, ∑ b ∈ range (2 * 2 ^ n), (if a &&& b = 0 then 1 else 0) =
        ∑ b ∈ range (2 ^ n), ((if a &&& (0 + 2 * b) = 0 then 1 else 0) +
          (if a &&& (1 + 2 * b) = 0 then 1 else 0)) := fun a => sum_range_two_mul _ _
    simp only [hs]
    have hbit : ∀ x y u v : ℕ, x < 2 → y < 2 →
        ((if (x + 2 * u) &&& (y + 2 * v) = 0 then 1 else 0) : ℕ) =
          (if x &&& y = 0 then 1 else 0) * (if u &&& v = 0 then 1 else 0) := by
      intro x y u v hx hy
      rw [land_add_two_mul x y u v hx hy]
      have hxy : x &&& y < 2 := by interval_cases x <;> interval_cases y <;> decide
      by_cases h1 : x &&& y = 0 <;> by_cases h2 : u &&& v = 0 <;> simp [h1, h2]
    simp only [hbit 0 0 _ _ (by norm_num) (by norm_num), hbit 0 1 _ _ (by norm_num) (by norm_num),
      hbit 1 0 _ _ (by norm_num) (by norm_num), hbit 1 1 _ _ (by norm_num) (by norm_num)]
    have h00 : ((if (0 : ℕ) &&& 0 = 0 then 1 else 0) : ℕ) = 1 := by decide
    have h01 : ((if (0 : ℕ) &&& 1 = 0 then 1 else 0) : ℕ) = 1 := by decide
    have h10 : ((if (1 : ℕ) &&& 0 = 0 then 1 else 0) : ℕ) = 1 := by decide
    have h11 : ((if (1 : ℕ) &&& 1 = 0 then 1 else 0) : ℕ) = 0 := by decide
    simp only [h00, h01, h10, h11, one_mul, zero_mul, add_zero, sum_add_distrib]
    rw [pow_succ, ← ih]
    ring

theorem rank_main (n : ℕ) (h_n : 3 ≤ n) :
    OpenTanuki.bilinearRank (Catalogue.exteriorProduct n ℂ) ≤ (3 ^ n) := by
  have _hn := h_n
  have e : OpenTanuki.bilinearRank (Catalogue.exteriorProduct n ℂ) =
      tensorRank (ExteriorAlgebras.tensor n ℂ) := algebraRank_structAlg _
  rw [e]
  let S : Finset (Fin (2 ^ n) × Fin (2 ^ n)) := univ.filter fun p => (p.1 : ℕ) &&& (p.2 : ℕ) = 0
  have hS : ∀ i j, (i, j) ∉ S → ∀ o, ExteriorAlgebras.tensor n ℂ i j o = 0 := by
    intro i j hij o
    have h : ¬ ((i : ℕ) &&& (j : ℕ) = 0) := by simpa [S] using hij
    simp [ExteriorAlgebras.tensor, h]
  refine (tensorRank_le_card_support_pairs _ S hS).trans (le_of_eq ?_)
  rw [← count n, card_eq_sum_ones, sum_filter, ← univ_product_univ, sum_product]
  rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range (2 ^ n), if a &&& b = 0 then 1 else 0)]
  refine sum_congr rfl fun a _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun b => if (a : ℕ) &&& b = 0 then 1 else 0)]


theorem main (n : ℕ) (h_n : 3 ≤ n) :
    OpenTanuki.bilinearBorderRank (Catalogue.exteriorProduct n ℂ) ≤ (3 ^ n) := by
  exact (OpenTanuki.bilinearBorderRank_le_bilinearRank _).trans (rank_main n h_n)

end ExteriorAlgebras.R003607