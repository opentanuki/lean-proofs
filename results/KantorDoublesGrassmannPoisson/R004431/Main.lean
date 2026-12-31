import Catalogue.KantorDoublesGrassmannPoisson
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Bilinear.NaiveBounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Bitwise

/-! Over the complex numbers, multiplication in the Kantor double `J(Γ_n)` of the Grassmann algebra has tensor rank
at most `3 · 3^n + n 3^(n-1)`. In the basis `e_S, ē_S` the products `e_S e_T`, `e_S ē_T` and `ē_S e_T` vanish unless
`S` and `T` are disjoint, which happens for `3^n` pairs each, and the bracket `ē_S ē_T` vanishes unless `S` and `T`
share exactly one element `j` and are otherwise disjoint, which happens for `3^(n-1)` pairs for each `j`. One product
per pair in the support suffices. -/

namespace KantorDoublesGrassmannPoisson.R004431
open OpenTanuki OpenTanuki.Phase1 Catalogue Finset

set_option linter.unusedSimpArgs false

theorem land_add_two_mul (x y u v : ℕ) (hx : x < 2) (hy : y < 2) :
    (x + 2 * u) &&& (y + 2 * v) = (x &&& y) + 2 * (u &&& v) := by
  have key := Nat.land_bit (decide (x = 1)) u (decide (y = 1)) v
  simp only [Nat.bit_val] at key
  rw [add_comm x, add_comm y, add_comm (x &&& y)]
  interval_cases x <;> interval_cases y <;> simpa using key

theorem sum_range_two_mul (M : ℕ) (h : ℕ → ℕ) :
    ∑ a ∈ range (2 * M), h a = ∑ a ∈ range M, (h (0 + 2 * a) + h (1 + 2 * a)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring_nf

theorem testBit_zero_add (e u : ℕ) (he : e < 2) : (e + 2 * u).testBit 0 = decide (e = 1) := by
  rw [Nat.testBit_zero]
  interval_cases e <;> simp

theorem testBit_succ_add (e u j : ℕ) (he : e < 2) : (e + 2 * u).testBit (j + 1) = u.testBit j := by
  rw [Nat.testBit_succ, show (e + 2 * u) / 2 = u by omega]

/-- The pairs with the bit `j` in both numbers and no other common bit. -/
def rcount (n j : ℕ) : ℕ :=
  ∑ x ∈ range (2 ^ n), ∑ y ∈ range (2 ^ n),
    if x.testBit j ∧ y.testBit j ∧ (x - 2 ^ j) &&& (y - 2 ^ j) = 0 then 1 else 0

theorem pt0 (e f u v : ℕ) (he : e < 2) (hf : f < 2) :
    (if (e + 2 * u).testBit 0 ∧ (f + 2 * v).testBit 0 ∧ (e + 2 * u - 2 ^ 0) &&& (f + 2 * v - 2 ^ 0) = 0
      then 1 else 0 : ℕ) = (if e = 1 ∧ f = 1 then 1 else 0) * (if u &&& v = 0 then 1 else 0) := by
  rw [testBit_zero_add e u he, testBit_zero_add f v hf]
  interval_cases e <;> interval_cases f <;> simp
  · have h := land_add_two_mul 0 0 u v (by norm_num) (by norm_num)
    simp only [zero_add, Nat.zero_and] at h
    rw [h]
    simp

theorem pt1 (e f u v j : ℕ) (he : e < 2) (hf : f < 2) :
    (if (e + 2 * u).testBit (j + 1) ∧ (f + 2 * v).testBit (j + 1) ∧
        (e + 2 * u - 2 ^ (j + 1)) &&& (f + 2 * v - 2 ^ (j + 1)) = 0 then 1 else 0 : ℕ) =
      (if e &&& f = 0 then 1 else 0) *
        (if u.testBit j ∧ v.testBit j ∧ (u - 2 ^ j) &&& (v - 2 ^ j) = 0 then 1 else 0) := by
  rw [testBit_succ_add e u j he, testBit_succ_add f v j hf]
  by_cases hu : u.testBit j
  · by_cases hv : v.testBit j
    · have hu' := Nat.ge_two_pow_of_testBit hu
      have hv' := Nat.ge_two_pow_of_testBit hv
      rw [show e + 2 * u - 2 ^ (j + 1) = e + 2 * (u - 2 ^ j) by rw [pow_succ]; omega,
        show f + 2 * v - 2 ^ (j + 1) = f + 2 * (v - 2 ^ j) by rw [pow_succ]; omega,
        land_add_two_mul e f _ _ he hf]
      have hef : e &&& f < 2 := by interval_cases e <;> interval_cases f <;> decide
      by_cases h1 : e &&& f = 0 <;> by_cases h2 : (u - 2 ^ j) &&& (v - 2 ^ j) = 0 <;> simp [hu, hv, h1, h2]
    · simp [hv]
  · simp [hu]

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

theorem rcount_zero (n : ℕ) : rcount (n + 1) 0 = 3 ^ n := by
  rw [rcount, pow_succ', sum_range_two_mul]
  have hs : ∀ a, ∑ b ∈ range (2 * 2 ^ n), (if a.testBit 0 ∧ b.testBit 0 ∧ (a - 2 ^ 0) &&& (b - 2 ^ 0) = 0
      then 1 else 0) = ∑ b ∈ range (2 ^ n), ((if a.testBit 0 ∧ (0 + 2 * b).testBit 0 ∧
        (a - 2 ^ 0) &&& (0 + 2 * b - 2 ^ 0) = 0 then 1 else 0) + (if a.testBit 0 ∧ (1 + 2 * b).testBit 0 ∧
        (a - 2 ^ 0) &&& (1 + 2 * b - 2 ^ 0) = 0 then 1 else 0)) := fun a => sum_range_two_mul _ _
  simp only [hs, pt0 0 0 _ _ (by norm_num) (by norm_num), pt0 0 1 _ _ (by norm_num) (by norm_num),
    pt0 1 0 _ _ (by norm_num) (by norm_num), pt0 1 1 _ _ (by norm_num) (by norm_num)]
  have e01 : ((0 : ℕ) = 1) = False := by decide
  have e11 : ((1 : ℕ) = 1) = True := by decide
  simp only [e01, e11, and_false, false_and, and_true, true_and, ↓reduceIte, one_mul, zero_mul,
    zero_add, sum_const_zero]
  exact count n

theorem rcount_succ (n j : ℕ) : rcount (n + 1) (j + 1) = 3 * rcount n j := by
  rw [rcount, rcount, pow_succ', sum_range_two_mul]
  have hs : ∀ a, ∑ b ∈ range (2 * 2 ^ n), (if a.testBit (j + 1) ∧ b.testBit (j + 1) ∧
      (a - 2 ^ (j + 1)) &&& (b - 2 ^ (j + 1)) = 0 then 1 else 0) =
      ∑ b ∈ range (2 ^ n), ((if a.testBit (j + 1) ∧ (0 + 2 * b).testBit (j + 1) ∧
        (a - 2 ^ (j + 1)) &&& (0 + 2 * b - 2 ^ (j + 1)) = 0 then 1 else 0) +
        (if a.testBit (j + 1) ∧ (1 + 2 * b).testBit (j + 1) ∧
        (a - 2 ^ (j + 1)) &&& (1 + 2 * b - 2 ^ (j + 1)) = 0 then 1 else 0)) := fun a => sum_range_two_mul _ _
  simp only [hs, pt1 0 0 _ _ j (by norm_num) (by norm_num), pt1 0 1 _ _ j (by norm_num) (by norm_num),
    pt1 1 0 _ _ j (by norm_num) (by norm_num), pt1 1 1 _ _ j (by norm_num) (by norm_num)]
  have h00 : ((if (0 : ℕ) &&& 0 = 0 then 1 else 0) : ℕ) = 1 := by decide
  have h01 : ((if (0 : ℕ) &&& 1 = 0 then 1 else 0) : ℕ) = 1 := by decide
  have h10 : ((if (1 : ℕ) &&& 0 = 0 then 1 else 0) : ℕ) = 1 := by decide
  have h11 : ((if (1 : ℕ) &&& 1 = 0 then 1 else 0) : ℕ) = 0 := by decide
  simp only [h00, h01, h10, h11, one_mul, zero_mul, add_zero, sum_add_distrib]
  ring

theorem rcount_eq : ∀ n j, j < n → rcount n j = 3 ^ (n - 1)
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, 0, _ => by rw [rcount_zero]; simp
  | n + 1, j + 1, h => by
    rw [rcount_succ, rcount_eq n j (by omega)]
    rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]
    ring

/-- A double sum over the numbers below `d + d` splits into four sums over the numbers below `d`. -/
theorem split4 (d : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ a ∈ range (d + d), ∑ b ∈ range (d + d), f a b =
      ∑ a ∈ range d, ∑ b ∈ range d, (f a b + f a (d + b) + f (d + a) b + f (d + a) (d + b)) := by
  simp only [sum_range_add, sum_add_distrib]
  ring

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    OpenTanuki.bilinearRank (Catalogue.kantorDoubleGrassmannMultiplication n ℂ) ≤ (3 * 3 ^ n + n * 3 ^ (n - 1)) := by
  have _hn := h_n
  have e : OpenTanuki.bilinearRank (Catalogue.kantorDoubleGrassmannMultiplication n ℂ) =
      tensorRank (KantorDoublesGrassmannPoisson.tensor n ℂ) := algebraRank_structAlg _
  rw [e]
  let P : ℕ → ℕ → ℕ → Prop := fun j x y =>
    x.testBit j ∧ y.testBit j ∧ (x - 2 ^ j) &&& (y - 2 ^ j) = 0
  let Q : ℕ → ℕ → Prop := fun a b =>
    (a < 2 ^ n ∧ b < 2 ^ n ∧ a &&& b = 0) ∨ (a < 2 ^ n ∧ 2 ^ n ≤ b ∧ a &&& (b - 2 ^ n) = 0) ∨
      (2 ^ n ≤ a ∧ b < 2 ^ n ∧ (a - 2 ^ n) &&& b = 0) ∨
      (2 ^ n ≤ a ∧ 2 ^ n ≤ b ∧ ∃ j : Fin n, P j (a - 2 ^ n) (b - 2 ^ n))
  classical
  let S : Finset (Fin (2 ^ (n + 1)) × Fin (2 ^ (n + 1))) := univ.filter fun p => Q p.1 p.2
  have hS : ∀ i j, (i, j) ∉ S → ∀ o, KantorDoublesGrassmannPoisson.tensor n ℂ i j o = 0 := by
    intro i j hij o
    have hQ : ¬ Q i j := by simpa [S] using hij
    simp only [Q, not_or, not_and, not_exists] at hQ
    obtain ⟨h1, h2, h3, h4⟩ := hQ
    simp only [KantorDoublesGrassmannPoisson.tensor, KantorDoublesGrassmannPoisson.grassmannCoeff,
      KantorDoublesGrassmannPoisson.bracketCoeff]
    split_ifs with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 <;> simp_all
    all_goals
      first
      | omega
      | (refine Finset.sum_eq_zero fun k _ => ?_
         split_ifs with hk1 hk2 <;> simp_all [P])
  refine (tensorRank_le_card_support_pairs _ S hS).trans ?_
  have hconv : S.card = ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)), if Q a b then 1 else 0 := by
    rw [card_eq_sum_ones, sum_filter, ← univ_product_univ, sum_product]
    rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range (2 ^ (n + 1)), if Q a b then 1 else 0)]
    refine sum_congr rfl fun x _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun b => if Q x b then 1 else 0)]
  rw [hconv, show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring, split4]
  have q1 : ∀ a b, a < 2 ^ n → b < 2 ^ n → (Q a b ↔ a &&& b = 0) := by
    intro a b ha hb
    constructor
    · rintro (⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩)
      · exact h
      all_goals omega
    · intro h
      exact Or.inl ⟨ha, hb, h⟩
  have q2 : ∀ a b, a < 2 ^ n → b < 2 ^ n → (Q a (2 ^ n + b) ↔ a &&& b = 0) := by
    intro a b ha hb
    constructor
    · rintro (⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩)
      · omega
      · simpa using h
      all_goals omega
    · intro h
      exact Or.inr (Or.inl ⟨ha, by omega, by simpa using h⟩)
  have q3 : ∀ a b, a < 2 ^ n → b < 2 ^ n → (Q (2 ^ n + a) b ↔ a &&& b = 0) := by
    intro a b ha hb
    constructor
    · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩)
      · omega
      · omega
      · simpa using h
      · omega
    · intro h
      exact Or.inr (Or.inr (Or.inl ⟨by omega, hb, by simpa using h⟩))
  have q4 : ∀ a b, a < 2 ^ n → b < 2 ^ n → (Q (2 ^ n + a) (2 ^ n + b) ↔ ∃ j : Fin n, P j a b) := by
    intro a b ha hb
    constructor
    · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩)
      · omega
      · omega
      · omega
      · simpa using h
    · intro h
      exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by simpa using h⟩))
  have hle : ∀ a ∈ range (2 ^ n), ∀ b ∈ range (2 ^ n),
      ((if Q a b then 1 else 0) + (if Q a (2 ^ n + b) then 1 else 0) + (if Q (2 ^ n + a) b then 1 else 0) +
        (if Q (2 ^ n + a) (2 ^ n + b) then 1 else 0) : ℕ) ≤
      3 * (if a &&& b = 0 then 1 else 0) + ∑ j : Fin n, (if P j a b then 1 else 0) := by
    intro a ha b hb
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    rw [if_congr (q1 a b ha' hb') rfl rfl, if_congr (q2 a b ha' hb') rfl rfl,
      if_congr (q3 a b ha' hb') rfl rfl, if_congr (q4 a b ha' hb') rfl rfl]
    have hex : ((if ∃ j : Fin n, P j a b then 1 else 0) : ℕ) ≤ ∑ j : Fin n, (if P j a b then 1 else 0) := by
      split_ifs with hj
      · obtain ⟨j, hj⟩ := hj
        have h1 : ((if P j a b then 1 else 0) : ℕ) = 1 := by simp [hj]
        calc (1 : ℕ) = (if P j a b then 1 else 0) := h1.symm
          _ ≤ _ := single_le_sum (f := fun j : Fin n => (if P j a b then 1 else 0 : ℕ))
            (fun _ _ => Nat.zero_le _) (mem_univ j)
      · exact Nat.zero_le _
    omega
  refine (sum_le_sum fun a ha => sum_le_sum fun b hb => hle a ha b hb).trans (le_of_eq ?_)
  simp only [sum_add_distrib, ← mul_sum]
  rw [count n]
  have hr : ∀ a ∈ range (2 ^ n), (∑ b ∈ range (2 ^ n), ∑ j : Fin n, (if P j a b then 1 else 0 : ℕ)) =
      ∑ j : Fin n, ∑ b ∈ range (2 ^ n), (if P j a b then 1 else 0 : ℕ) := fun a _ => sum_comm
  rw [sum_congr rfl hr, sum_comm]
  have hj : ∀ j : Fin n, (∑ a ∈ range (2 ^ n), ∑ b ∈ range (2 ^ n), (if P j a b then 1 else 0 : ℕ)) =
      3 ^ (n - 1) := fun j => rcount_eq n j j.2
  rw [sum_congr rfl fun j _ => hj j]
  simp

end KantorDoublesGrassmannPoisson.R004431