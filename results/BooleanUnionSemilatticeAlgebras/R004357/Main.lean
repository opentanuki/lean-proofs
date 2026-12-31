import Catalogue.BooleanUnionSemilatticeAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.Nat.Bitwise

namespace BooleanUnionSemilatticeAlgebras.R004357
open OpenTanuki Catalogue

section Families

open MvPolynomial StraightLine

variable {F : Type*} [CommRing F] {N : ℕ}

/-- A family of `m` sums of reachable polynomials costs `m` additions. -/
theorem reach_add_family {w : Costs} {c : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    (h : Reaches w c S) (f g : ℕ → MvPolynomial (Fin N) F) :
    ∀ m, (∀ i < m, f i ∈ S) → (∀ i < m, g i ∈ S) →
      Reaches w (c + m * w.add) (S ∪ {p | ∃ i < m, p = f i + g i})
  | 0 => fun _ _ => h.mono (by simp) (by
      rintro p (hp | ⟨i, hi, -⟩)
      · exact hp
      · omega)
  | m + 1 => fun hf hg => by
    have ih := reach_add_family h f g m (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))
    have h2 := ih.add (f := f m) (g := g m) (Or.inl (hf m (by omega))) (Or.inl (hg m (by omega)))
    refine h2.mono (le_of_eq (by ring)) ?_
    rintro p (hp | ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inl hp)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
      · exact Or.inl rfl

/-- A family of `m` differences of reachable polynomials costs `m` additions. -/
theorem reach_sub_family {w : Costs} {c : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    (h : Reaches w c S) (f g : ℕ → MvPolynomial (Fin N) F) :
    ∀ m, (∀ i < m, f i ∈ S) → (∀ i < m, g i ∈ S) →
      Reaches w (c + m * w.add) (S ∪ {p | ∃ i < m, p = f i - g i})
  | 0 => fun _ _ => h.mono (by simp) (by
      rintro p (hp | ⟨i, hi, -⟩)
      · exact hp
      · omega)
  | m + 1 => fun hf hg => by
    have ih := reach_sub_family h f g m (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))
    have h2 := ih.sub (f := f m) (g := g m) (Or.inl (hf m (by omega))) (Or.inl (hg m (by omega)))
    refine h2.mono (le_of_eq (by ring)) ?_
    rintro p (hp | ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inl hp)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
      · exact Or.inl rfl

/-- A family of `m` scalar multiples of reachable polynomials costs `m` scalar
multiplications. -/
theorem reach_smul_family {w : Costs} {c : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    (h : Reaches w c S) (a : F) (f : ℕ → MvPolynomial (Fin N) F) :
    ∀ m, (∀ i < m, f i ∈ S) → Reaches w (c + m * w.smul) (S ∪ {p | ∃ i < m, p = a • f i})
  | 0 => fun _ => h.mono (by simp) (by
      rintro p (hp | ⟨i, hi, -⟩)
      · exact hp
      · omega)
  | m + 1 => fun hf => by
    have ih := reach_smul_family h a f m (fun i hi => hf i (by omega))
    have h2 := ih.smul a (f := f m) (Or.inl (hf m (by omega)))
    refine h2.mono (le_of_eq (by ring)) ?_
    rintro p (hp | ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inl hp)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
      · exact Or.inl rfl

/-- A sum over `2m` indices is the sum over the pairs `2i, 2i + 1`. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ m, ∑ i ∈ Finset.range (2 * m), f i = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1))
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul f m, Finset.sum_range_succ, add_assoc]

end Families


section Dyadic

open MvPolynomial StraightLine

variable {F : Type*} [CommRing F] {N : ℕ}

/-- Appending the bits `a, b < 2` to `u, v` commutes with the bitwise exclusive or. -/
theorem xor_bits (a b u v : ℕ) (ha : a < 2) (hb : b < 2) :
    (2 * u + a) ^^^ (2 * v + b) = 2 * (u ^^^ v) + (a ^^^ b) := by
  have key := Nat.xor_bit (decide (a = 1)) u (decide (b = 1)) v
  simp only [Nat.bit_val] at key
  interval_cases a <;> interval_cases b <;> simpa using key

theorem xor00 (u v : ℕ) : (2 * u) ^^^ (2 * v) = 2 * (u ^^^ v) := by
  simpa using xor_bits 0 0 u v (by norm_num) (by norm_num)

theorem xor01 (u v : ℕ) : (2 * u) ^^^ (2 * v + 1) = 2 * (u ^^^ v) + 1 := by
  simpa using xor_bits 0 1 u v (by norm_num) (by norm_num)

theorem xor10 (u v : ℕ) : (2 * u + 1) ^^^ (2 * v) = 2 * (u ^^^ v) + 1 := by
  simpa using xor_bits 1 0 u v (by norm_num) (by norm_num)

theorem xor11 (u v : ℕ) : (2 * u + 1) ^^^ (2 * v + 1) = 2 * (u ^^^ v) := by
  simpa using xor_bits 1 1 u v (by norm_num) (by norm_num)

/-- The dyadic convolution of two families of length `2^n`. -/
noncomputable def dconv (n : ℕ) (x y : ℕ → MvPolynomial (Fin N) F) (o : ℕ) :
    MvPolynomial (Fin N) F :=
  ∑ i ∈ Finset.range (2 ^ n), ∑ j ∈ Finset.range (2 ^ n), if i ^^^ j = o then x i * y j else 0

theorem sum_pow_succ (n : ℕ) (f : ℕ → MvPolynomial (Fin N) F) :
    ∑ i ∈ Finset.range (2 ^ (n + 1)), f i =
      ∑ i ∈ Finset.range (2 ^ n), (f (2 * i) + f (2 * i + 1)) := by
  rw [pow_succ', sum_range_two_mul]

theorem dconv_even (n : ℕ) (x y : ℕ → MvPolynomial (Fin N) F) (o : ℕ) :
    dconv (n + 1) x y (2 * o) = dconv n (fun i => x (2 * i)) (fun j => y (2 * j)) o +
      dconv n (fun i => x (2 * i + 1)) (fun j => y (2 * j + 1)) o := by
  unfold dconv
  simp only [sum_pow_succ]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (2 * (i ^^^ j) = 2 * o) ↔ (i ^^^ j = o) := by omega
  have e2 : ¬ (2 * (i ^^^ j) + 1 = 2 * o) := by omega
  simp only [xor00, xor01, xor10, xor11, e1, e2, ↓reduceIte, add_zero, zero_add]

theorem dconv_odd (n : ℕ) (x y : ℕ → MvPolynomial (Fin N) F) (o : ℕ) :
    dconv (n + 1) x y (2 * o + 1) = dconv n (fun i => x (2 * i)) (fun j => y (2 * j + 1)) o +
      dconv n (fun i => x (2 * i + 1)) (fun j => y (2 * j)) o := by
  unfold dconv
  simp only [sum_pow_succ]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (2 * (i ^^^ j) + 1 = 2 * o + 1) ↔ (i ^^^ j = o) := by omega
  have e2 : ¬ (2 * (i ^^^ j) = 2 * o + 1) := by omega
  simp only [xor00, xor01, xor10, xor11, e1, e2, ↓reduceIte, add_zero, zero_add]

theorem dconv_add (n : ℕ) (x0 x1 y0 y1 : ℕ → MvPolynomial (Fin N) F) (o : ℕ) :
    dconv n (fun i => x0 i + x1 i) (fun j => y0 j + y1 j) o +
      dconv n (fun i => x0 i - x1 i) (fun j => y0 j - y1 j) o =
        (2 : F) • (dconv n x0 y0 o + dconv n x1 y1 o) := by
  simp only [dconv, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [two_smul]; ring
  · simp

theorem dconv_sub (n : ℕ) (x0 x1 y0 y1 : ℕ → MvPolynomial (Fin N) F) (o : ℕ) :
    dconv n (fun i => x0 i + x1 i) (fun j => y0 j + y1 j) o -
      dconv n (fun i => x0 i - x1 i) (fun j => y0 j - y1 j) o =
        (2 : F) • (dconv n x0 y1 o + dconv n x1 y0 o) := by
  simp only [dconv, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [two_smul]; ring
  · simp

/-- Dyadic convolution of two reachable families of length `2^n`, scaled by `2^n`, costs `2^n`
products and `3 n 2^n` additions. -/
theorem dyadic_reach (w : Costs) : ∀ (n : ℕ) {c : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    (x y : ℕ → MvPolynomial (Fin N) F), Reaches w c S → (∀ i < 2 ^ n, x i ∈ S) →
      (∀ i < 2 ^ n, y i ∈ S) →
      Reaches w (c + 2 ^ n * w.mul + 3 * n * 2 ^ n * w.add)
        (S ∪ {p | ∃ o < 2 ^ n, p = (2 : F) ^ n • dconv n x y o})
  | 0, c, S, x, y, h, hx, hy => by
    have h1 := h.mul (hx 0 (by norm_num)) (hy 0 (by norm_num))
    refine h1.mono (by simp) ?_
    rintro p (hp | ⟨o, ho, rfl⟩)
    · exact Or.inr hp
    · have : o = 0 := by simpa using ho
      subst this
      left
      simp [dconv]
  | n + 1, c, S, x, y, h, hx, hy => by
    have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    have hx0 : ∀ i < 2 ^ n, x (2 * i) ∈ S := fun i hi => hx _ (by omega)
    have hx1 : ∀ i < 2 ^ n, x (2 * i + 1) ∈ S := fun i hi => hx _ (by omega)
    have hy0 : ∀ i < 2 ^ n, y (2 * i) ∈ S := fun i hi => hy _ (by omega)
    have hy1 : ∀ i < 2 ^ n, y (2 * i + 1) ∈ S := fun i hi => hy _ (by omega)
    have h1 := reach_add_family h (fun i => x (2 * i)) (fun i => x (2 * i + 1)) (2 ^ n) hx0 hx1
    have h2 := reach_sub_family h1 (fun i => x (2 * i)) (fun i => x (2 * i + 1)) (2 ^ n)
      (fun i hi => Or.inl (hx0 i hi)) (fun i hi => Or.inl (hx1 i hi))
    have h3 := reach_add_family h2 (fun i => y (2 * i)) (fun i => y (2 * i + 1)) (2 ^ n)
      (fun i hi => Or.inl (Or.inl (hy0 i hi))) (fun i hi => Or.inl (Or.inl (hy1 i hi)))
    have h4 := reach_sub_family h3 (fun i => y (2 * i)) (fun i => y (2 * i + 1)) (2 ^ n)
      (fun i hi => Or.inl (Or.inl (Or.inl (hy0 i hi))))
      (fun i hi => Or.inl (Or.inl (Or.inl (hy1 i hi))))
    have h5 := dyadic_reach w n (fun i => x (2 * i) + x (2 * i + 1))
      (fun i => y (2 * i) + y (2 * i + 1)) h4
      (fun i hi => Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))))
      (fun i hi => Or.inl (Or.inr ⟨i, hi, rfl⟩))
    have h6 := dyadic_reach w n (fun i => x (2 * i) - x (2 * i + 1))
      (fun i => y (2 * i) - y (2 * i + 1)) h5
      (fun i hi => Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))))
      (fun i hi => Or.inl (Or.inr ⟨i, hi, rfl⟩))
    have h7 := reach_add_family h6
      (fun o => (2 : F) ^ n • dconv n (fun i => x (2 * i) + x (2 * i + 1))
        (fun i => y (2 * i) + y (2 * i + 1)) o)
      (fun o => (2 : F) ^ n • dconv n (fun i => x (2 * i) - x (2 * i + 1))
        (fun i => y (2 * i) - y (2 * i + 1)) o) (2 ^ n)
      (fun o ho => Or.inl (Or.inr ⟨o, ho, rfl⟩)) (fun o ho => Or.inr ⟨o, ho, rfl⟩)
    have h8 := reach_sub_family h7
      (fun o => (2 : F) ^ n • dconv n (fun i => x (2 * i) + x (2 * i + 1))
        (fun i => y (2 * i) + y (2 * i + 1)) o)
      (fun o => (2 : F) ^ n • dconv n (fun i => x (2 * i) - x (2 * i + 1))
        (fun i => y (2 * i) - y (2 * i + 1)) o) (2 ^ n)
      (fun o ho => Or.inl (Or.inl (Or.inr ⟨o, ho, rfl⟩)))
      (fun o ho => Or.inl (Or.inr ⟨o, ho, rfl⟩))
    refine h8.mono (le_of_eq (by rw [h2n]; ring)) ?_
    rintro p (hp | ⟨o, ho, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hp)))))))
    · rcases Nat.even_or_odd' o with ⟨k, rfl | rfl⟩
      · refine Or.inl (Or.inr ⟨k, by omega, ?_⟩)
        show _ = (2 : F) ^ n • dconv n _ _ k + (2 : F) ^ n • dconv n _ _ k
        rw [← smul_add, dconv_add, smul_smul, ← pow_succ, dconv_even]
      · refine Or.inr ⟨k, by omega, ?_⟩
        show _ = (2 : F) ^ n • dconv n _ _ k - (2 : F) ^ n • dconv n _ _ k
        rw [← smul_sub, dconv_sub, smul_smul, ← pow_succ, dconv_odd]

end Dyadic


section Union

open MvPolynomial StraightLine

variable {F : Type*} [CommRing F] {N : ℕ}

/-- Appending the bits `a, b < 2` to `u, v` commutes with the bitwise or. -/
theorem or_bits (a b u v : ℕ) (ha : a < 2) (hb : b < 2) :
    (2 * u + a) ||| (2 * v + b) = 2 * (u ||| v) + (a ||| b) := by
  have key := Nat.lor_bit (decide (a = 1)) u (decide (b = 1)) v
  simp only [Nat.bit_val] at key
  interval_cases a <;> interval_cases b <;> simpa using key

theorem or00 (u v : ℕ) : (2 * u) ||| (2 * v) = 2 * (u ||| v) := by
  simpa using or_bits 0 0 u v (by norm_num) (by norm_num)

theorem or01 (u v : ℕ) : (2 * u) ||| (2 * v + 1) = 2 * (u ||| v) + 1 := by
  simpa using or_bits 0 1 u v (by norm_num) (by norm_num)

theorem or10 (u v : ℕ) : (2 * u + 1) ||| (2 * v) = 2 * (u ||| v) + 1 := by
  simpa using or_bits 1 0 u v (by norm_num) (by norm_num)

theorem or11 (u v : ℕ) : (2 * u + 1) ||| (2 * v + 1) = 2 * (u ||| v) + 1 := by
  simpa using or_bits 1 1 u v (by norm_num) (by norm_num)

/-- The union convolution of two families of length `2^n`. -/
noncomputable def oconv (n : ℕ) (x y : ℕ → MvPolynomial (Fin N) F) (o : ℕ) :
    MvPolynomial (Fin N) F :=
  ∑ i ∈ Finset.range (2 ^ n), ∑ j ∈ Finset.range (2 ^ n), if i ||| j = o then x i * y j else 0

theorem oconv_even (n : ℕ) (x y : ℕ → MvPolynomial (Fin N) F) (o : ℕ) :
    oconv (n + 1) x y (2 * o) = oconv n (fun i => x (2 * i)) (fun j => y (2 * j)) o := by
  unfold oconv
  simp only [sum_pow_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (2 * (i ||| j) = 2 * o) ↔ (i ||| j = o) := by omega
  have e2 : ¬ (2 * (i ||| j) + 1 = 2 * o) := by omega
  simp only [or00, or01, or10, or11, e1, e2, ↓reduceIte, add_zero]

theorem oconv_odd (n : ℕ) (x y : ℕ → MvPolynomial (Fin N) F) (o : ℕ) :
    oconv (n + 1) x y (2 * o + 1) =
      oconv n (fun i => x (2 * i) + x (2 * i + 1)) (fun j => y (2 * j) + y (2 * j + 1)) o -
        oconv n (fun i => x (2 * i)) (fun j => y (2 * j)) o := by
  unfold oconv
  simp only [sum_pow_succ]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (2 * (i ||| j) + 1 = 2 * o + 1) ↔ (i ||| j = o) := by omega
  have e2 : ¬ (2 * (i ||| j) = 2 * o + 1) := by omega
  simp only [or00, or01, or10, or11, e1, e2, ↓reduceIte, zero_add]
  split_ifs
  · ring
  · simp

/-- The number of additions of the recursive program for the union convolution. -/
def ucost : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * ucost n + 3 * 2 ^ n

theorem two_mul_ucost : ∀ n, 2 * ucost n = 3 * n * 2 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [ucost, pow_succ]
    nlinarith [two_mul_ucost n]

/-- Union convolution of two reachable families of length `2^n` costs `2^n` products and
`3 n 2^(n-1)` additions. -/
theorem union_reach (w : Costs) : ∀ (n : ℕ) {c : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    (x y : ℕ → MvPolynomial (Fin N) F), Reaches w c S → (∀ i < 2 ^ n, x i ∈ S) →
      (∀ i < 2 ^ n, y i ∈ S) →
      Reaches w (c + 2 ^ n * w.mul + ucost n * w.add)
        (S ∪ {p | ∃ o < 2 ^ n, p = oconv n x y o})
  | 0, c, S, x, y, h, hx, hy => by
    have h1 := h.mul (hx 0 (by norm_num)) (hy 0 (by norm_num))
    refine h1.mono (by simp [ucost]) ?_
    rintro p (hp | ⟨o, ho, rfl⟩)
    · exact Or.inr hp
    · have : o = 0 := by simpa using ho
      subst this
      left
      simp [oconv]
  | n + 1, c, S, x, y, h, hx, hy => by
    have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    have hx0 : ∀ i < 2 ^ n, x (2 * i) ∈ S := fun i hi => hx _ (by omega)
    have hx1 : ∀ i < 2 ^ n, x (2 * i + 1) ∈ S := fun i hi => hx _ (by omega)
    have hy0 : ∀ i < 2 ^ n, y (2 * i) ∈ S := fun i hi => hy _ (by omega)
    have hy1 : ∀ i < 2 ^ n, y (2 * i + 1) ∈ S := fun i hi => hy _ (by omega)
    have h1 := union_reach w n (fun i => x (2 * i)) (fun i => y (2 * i)) h hx0 hy0
    have h2 := reach_add_family h1 (fun i => x (2 * i)) (fun i => x (2 * i + 1)) (2 ^ n)
      (fun i hi => Or.inl (hx0 i hi)) (fun i hi => Or.inl (hx1 i hi))
    have h3 := reach_add_family h2 (fun i => y (2 * i)) (fun i => y (2 * i + 1)) (2 ^ n)
      (fun i hi => Or.inl (Or.inl (hy0 i hi))) (fun i hi => Or.inl (Or.inl (hy1 i hi)))
    have h4 := union_reach w n (fun i => x (2 * i) + x (2 * i + 1))
      (fun i => y (2 * i) + y (2 * i + 1)) h3
      (fun i hi => Or.inl (Or.inr ⟨i, hi, rfl⟩)) (fun i hi => Or.inr ⟨i, hi, rfl⟩)
    have h5 := reach_sub_family h4
      (fun o => oconv n (fun i => x (2 * i) + x (2 * i + 1)) (fun i => y (2 * i) + y (2 * i + 1)) o)
      (fun o => oconv n (fun i => x (2 * i)) (fun i => y (2 * i)) o) (2 ^ n)
      (fun o ho => Or.inr ⟨o, ho, rfl⟩)
      (fun o ho => Or.inl (Or.inl (Or.inl (Or.inr ⟨o, ho, rfl⟩))))
    refine h5.mono (le_of_eq (by simp only [ucost]; rw [h2n]; ring)) ?_
    rintro p (hp | ⟨o, ho, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hp))))
    · rcases Nat.even_or_odd' o with ⟨k, rfl | rfl⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, by omega, oconv_even n x y k⟩))))
      · exact Or.inr ⟨k, by omega, oconv_odd n x y k⟩

end Union


theorem main (n : ℕ) (F : Type) [Field F] :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.BooleanUnionSemilatticeAlgebras.basis n F) (Catalogue.BooleanUnionSemilatticeAlgebras.basis n F) (Catalogue.BooleanUnionSemilatticeAlgebras.basis n F) (Catalogue.booleanSemilatticeMultiplication n F)) ≤ (2 ^ n + 3 * n * 2 ^ (n - 1)) := by
  have hT : structureTensor (BooleanUnionSemilatticeAlgebras.basis n F) =
      fun i j o => if i.val ||| j.val = o.val then 1 else 0 := by
    funext i j o
    rw [structureTensor_apply, BooleanUnionSemilatticeAlgebras.basis_mul_basis n F i j
      ⟨(i : ℕ) ||| j, Nat.or_lt_two_pow i.isLt j.isLt⟩ rfl, Module.Basis.repr_self,
      Finsupp.single_apply]
    simp only [Fin.ext_iff]
  rw [Catalogue.booleanSemilatticeMultiplication, coordinatePolynomialsIn_mul]
  let x : ℕ → MvPolynomial (Fin (2 ^ n + 2 ^ n)) F := fun i =>
    if h : i < 2 ^ n then MvPolynomial.X (Fin.castAdd (2 ^ n) ⟨i, h⟩) else 0
  let y : ℕ → MvPolynomial (Fin (2 ^ n + 2 ^ n)) F := fun j =>
    if h : j < 2 ^ n then MvPolynomial.X (Fin.natAdd (2 ^ n) ⟨j, h⟩) else 0
  have h0 := StraightLine.Reaches.inputs (F := F) (n := 2 ^ n + 2 ^ n) StraightLine.Costs.total
  have h1 := union_reach StraightLine.Costs.total n x y h0
    (fun i hi => by simp only [x, hi, ↓reduceDIte]; exact Set.mem_range_self _)
    (fun i hi => by simp only [y, hi, ↓reduceDIte]; exact Set.mem_range_self _)
  have hc := h1.computableWithin
    (f := Tensor.bilinearPolynomial (structureTensor (BooleanUnionSemilatticeAlgebras.basis n F)))
    (fun o => by
      refine Or.inr ⟨o, o.isLt, ?_⟩
      rw [Tensor.bilinearPolynomial_eq_sum, oconv, Finset.sum_range, hT]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [x, y, i.isLt, j.isLt, ↓reduceDIte, Fin.eta]
      split_ifs <;> simp)
  refine (Nat.sInf_le hc).trans ?_
  simp only [StraightLine.Costs.total, zero_add, mul_one]
  have h2 := two_mul_ucost n
  rcases n with _ | m
  · simp [ucost]
  · have h3 : 2 * ucost (m + 1) = 2 * (3 * (m + 1) * 2 ^ m) := by rw [h2]; ring
    have h4 := Nat.eq_of_mul_eq_mul_left (by norm_num) h3
    rw [h4, Nat.add_sub_cancel]

end BooleanUnionSemilatticeAlgebras.R004357