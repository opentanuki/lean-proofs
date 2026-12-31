import Catalogue.NortonAlgebrasHammingGraphs
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.KoszulCertificate
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Field

/-! The Norton algebra `N(H(1, q), V_1)`, `q ≥ 4`, with basis `χ_1, …, χ_{q-1}` and product
`χ_a ⋆ χ_b = χ_{a+b}` for `a + b ≢ 0 (mod q)`, has border rank `q` over `ℂ`. It is the restriction of the
group algebra of `ℤ/q` to the nonzero characters, which has rank `q` by the discrete Fourier
transform at a primitive `q`-th root of unity; this gives the upper bound. For the lower bound,
restrict the first mode to `χ_1, χ_2, χ_3`: the Koszul flattening of degree `1` has a
`(2q - 1) × (2q - 1)` submatrix, upper triangular with diagonal entries `±1`, which gives
`2q - 1 ≤ 2 r` for the border rank `r`. -/

namespace NortonAlgebrasHammingGraphs.R004513
open OpenTanuki Catalogue NortonAlgebrasHammingGraphs

theorem words_one (q : ℕ) : words q 1 1 = (List.range' 1 (q - 1)).map fun a => [a] := by
  simp only [words, List.map_nil, List.nil_append, List.map_cons]
  generalize List.range' 1 (q - 1) = l
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem word_eq (q a : ℕ) (ha : a < q - 1) : word 1 q 1 a = [a + 1] := by
  simp only [word, words_one]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp [List.getElem_range']
  omega

/-- The Norton product of `χ_{a+1}` and `χ_{b+1}` on the letters `1, …, q - 1`. -/
def Tz (q : ℕ) : Tensor (q - 1) (q - 1) (q - 1) ℤ := fun a b c =>
  if ((a : ℕ) + 1 + ((b : ℕ) + 1)) % q = (c : ℕ) + 1 then 1 else 0

theorem tensor_val (q : ℕ) (a b c : Fin (Nat.choose 1 1 * (q - 1) ^ 1)) :
    NortonAlgebrasHammingGraphs.tensor 1 q 1 ℂ a b c =
      ((Tz q ⟨a, by simpa using a.isLt⟩ ⟨b, by simpa using b.isLt⟩ ⟨c, by simpa using c.isLt⟩ : ℤ) : ℂ) := by
  have ha : (a : ℕ) < q - 1 := by simpa using a.isLt
  have hb : (b : ℕ) < q - 1 := by simpa using b.isLt
  have hc : (c : ℕ) < q - 1 := by simpa using c.isLt
  simp only [NortonAlgebrasHammingGraphs.tensor, Tz, word_eq q a ha, word_eq q b hb, word_eq q c hc,
    add, weight, List.zipWith_cons_cons, List.zipWith_nil_left]
  split_ifs with h1 h2 h2 <;> simp_all

/-- The entries of `Tz` without the reduction modulo `q`, valid for sums below `2q`. -/
def tz (q v b c : ℕ) : ℤ := if v + 1 + (b + 1) < q then (if v + 1 + (b + 1) = c + 1 then 1 else 0)
  else (if v + 1 + (b + 1) - q = c + 1 then 1 else 0)

theorem tz_eq (q : ℕ) (v b c : Fin (q - 1)) (hv : (v : ℕ) < 3) :
    Tz q v b c = tz q v b c := by
  have := b.isLt
  have := c.isLt
  simp only [Tz, tz]
  by_cases h : (v : ℕ) + 1 + ((b : ℕ) + 1) < q
  · rw [Nat.mod_eq_of_lt h]
    simp [h]
  · have h2 : ((v : ℕ) + 1 + ((b : ℕ) + 1)) % q = (v : ℕ) + 1 + ((b : ℕ) + 1) - q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2]
    simp [h]

/-- The restriction to the letters `1, 2, 3`. -/
def Msel (q : ℕ) : Fin 3 → Fin (q - 1) → ℤ := fun v x => if (x : ℕ) = v then 1 else 0

theorem msel_sum (q : ℕ) (hq : 4 ≤ q) (v : Fin 3) (b c : Fin (q - 1)) :
    ∑ x, Msel q v x * Tz q x b c = tz q v b c := by
  rw [Finset.sum_eq_single ⟨v, by omega⟩]
  · simp only [Msel, ↓reduceIte, one_mul]
    exact tz_eq q _ b c v.isLt
  · intro x _ hx
    simp only [Msel]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by intro h; exact hx (Fin.ext h))), zero_mul]
  · simp

/-- The restricted first index of the row of the `t`-th entry of the minor. -/
def rI (q t : ℕ) : ℕ := if t = 0 then 0 else if t = 1 then 1 else if t ≤ q - 1 then 1 else 2
/-- The second index of the row of the `t`-th entry of the minor. -/
def rB (q t : ℕ) : ℕ := if t = 0 ∨ t = 1 ∨ t = q then q - 2 else if t ≤ q - 1 then t - 2 else t - q - 1
/-- The first index of the column of the `t`-th entry of the minor. -/
def cU (q t : ℕ) : ℕ := if t = 0 then 0 else if t = 1 then 1 else if t ≤ q - 1 then 0 else if t = q then 1 else 0
/-- The second index of the column of the `t`-th entry of the minor. -/
def cV (q t : ℕ) : ℕ := if t = 0 then 1 else if t = 1 then 2 else if t ≤ q - 1 then 1 else 2
/-- The output index of the column of the `t`-th entry of the minor. -/
def cC (q t : ℕ) : ℕ := if t = 0 then 0 else if t = 1 then 1 else if t ≤ q - 1 then t - 1 else if t = q then 0
  else t - q

/-- The entries of the minor. -/
def Kv (q x z : ℕ) : ℤ :=
  if x = z then (if x ≤ 1 then 1 else -1) else if x = 0 ∧ z = q + 1 then 1
  else if x = q - 1 ∧ z = q then 1 else 0

/-- The inverse of the minor. -/
def Bv (q z y : ℕ) : ℤ :=
  if z = y then (if z ≤ 1 then 1 else -1) else if z = 0 ∧ y = q + 1 then 1
  else if z = q - 1 ∧ y = q then -1 else 0

/-- An entry of the Koszul flattening of the restriction, in coordinates. -/
def ev (q i b u v c : ℕ) : ℤ :=
  (if i = u then tz q v b c else 0) - (if i = v then tz q u b c else 0)

set_option maxHeartbeats 4000000 in
theorem kv_nat (q : ℕ) (hq : 4 ≤ q) (x z : ℕ) (hx : x < 2 * q - 1) :
    ev q (rI q x) (rB q x) (cU q z) (cV q z) (cC q z) = Kv q x z := by
  unfold ev tz rI rB cU cV cC Kv
  split_ifs <;> first | (exfalso; omega) | ring1

/-- The rows of the minor. -/
def rows (q : ℕ) (hq : 4 ≤ q) (t : Fin (2 * q - 1)) : Fin 3 × Fin (q - 1) :=
  (⟨rI q t, by unfold rI; split_ifs <;> omega⟩, ⟨rB q t, by have := t.isLt; unfold rB; split_ifs <;> omega⟩)

/-- The columns of the minor. -/
def cols (q : ℕ) (hq : 4 ≤ q) (t : Fin (2 * q - 1)) : (Fin 3 × Fin 3) × Fin (q - 1) :=
  ((⟨cU q t, by unfold cU; split_ifs <;> omega⟩, ⟨cV q t, by unfold cV; split_ifs <;> omega⟩),
    ⟨cC q t, by have := t.isLt; unfold cC; split_ifs <;> omega⟩)

theorem entry (q : ℕ) (hq : 4 ≤ q) (x z : Fin (2 * q - 1)) :
    koszulRestrictedEntry (Tz q) (Msel q) (rows q hq x) (cols q hq z) = Kv q x z := by
  rw [← kv_nat q hq x z x.isLt]
  have hlt : cU q z < cV q z := by unfold cU cV; split_ifs <;> omega
  simp only [koszulRestrictedEntry, msel_sum q hq, rows, cols, Fin.mk_lt_mk, hlt, ↓reduceIte, ev,
    Fin.ext_iff]

theorem hB (q : ℕ) (hq : 4 ≤ q) (x y : Fin (2 * q - 1)) :
    ∑ z, koszulRestrictedEntry (Tz q) (Msel q) (rows q hq x) (cols q hq z) * Bv q z y =
      if x = y then 1 else 0 := by
  simp only [entry]
  have hx := x.isLt
  have hy := y.isLt
  by_cases h1 : (y : ℕ) = q + 1
  · rw [Fintype.sum_eq_add y (⟨0, by omega⟩ : Fin (2 * q - 1)) (by intro h; simp [Fin.ext_iff] at h; omega)]
    · simp only [Kv, Bv, h1, Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | ring1 | simp_all
    · intro z hz
      simp only [Fin.ext_iff, ne_eq] at hz
      simp only [Bv, h1]
      split_ifs <;> first | (exfalso; omega) | ring1
  · by_cases h2 : (y : ℕ) = q
    · rw [Fintype.sum_eq_add y (⟨q - 1, by omega⟩ : Fin (2 * q - 1)) (by intro h; simp [Fin.ext_iff] at h; omega)]
      · simp only [Kv, Bv, h2, Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | ring1 | simp_all
      · intro z hz
        simp only [Fin.ext_iff, ne_eq] at hz
        simp only [Bv, h2]
        split_ifs <;> first | (exfalso; omega) | ring1
    · rw [Finset.sum_eq_single y]
      · simp only [Kv, Bv, Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | ring1
      · intro z _ hz
        have hz' : (z : ℕ) ≠ y := fun h => hz (Fin.ext h)
        simp only [Bv, hz', ↓reduceIte]
        split_ifs <;> first | (exfalso; omega) | ring1
      · simp

theorem lower (q : ℕ) (hq : 4 ≤ q) : q ≤ borderRank (fun i j o => ((Tz q i j o : ℤ) : ℂ)) := by
  have h := le_borderRank_of_int_koszul ℂ (Tz q) (Msel q) (rows q hq) (cols q hq) (fun z y => Bv q z y) 1
    (fun x y => hB q hq x y) (by norm_num)
  change 2 * q - 1 ≤ 2 * _ at h
  omega

theorem dvd_iff (q s c : ℕ) (hq : 1 ≤ q) (hs : s < 2 * q) (hc : c + 1 < q) :
    q ∣ s + (q - (c + 1)) ↔ (s < q ∧ s = c + 1) ∨ (q ≤ s ∧ s - q = c + 1) := by
  constructor
  · rintro ⟨m, hm⟩
    have h1 : m < 3 := by
      by_contra h
      have : q * 3 ≤ q * m := Nat.mul_le_mul_left q (by omega)
      omega
    interval_cases m <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩

theorem upper (q : ℕ) (hq : 4 ≤ q) : borderRank (fun i j o => ((Tz q i j o : ℤ) : ℂ)) ≤ q := by
  have hq0 : q ≠ 0 := by omega
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / q) with hω_def
  have hω : IsPrimitiveRoot ω q := Complex.isPrimitiveRoot_exp q hq0
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  refine (borderRank_le_tensorRank _).trans (tensorRank_le
    { a := fun l a => ω ^ ((l : ℕ) * ((a : ℕ) + 1))
      b := fun l b => ω ^ ((l : ℕ) * ((b : ℕ) + 1))
      c := fun l c => ω ^ ((l : ℕ) * (q - ((c : ℕ) + 1))) / q
      coefficients := fun a b c => ?_ })
  have hc := c.isLt
  have ha := a.isLt
  have hb := b.isLt
  set k := ((a : ℕ) + 1 + ((b : ℕ) + 1)) + (q - ((c : ℕ) + 1)) with hk
  have hterm : ∀ l : Fin q, ω ^ ((l : ℕ) * ((a : ℕ) + 1)) * ω ^ ((l : ℕ) * ((b : ℕ) + 1)) *
      (ω ^ ((l : ℕ) * (q - ((c : ℕ) + 1))) / q) = (ω ^ k) ^ (l : ℕ) / q := by
    intro l
    rw [← pow_mul, ← pow_add, mul_div_assoc', ← pow_add]
    congr 2
    rw [hk]
    ring
  rw [Finset.sum_congr rfl fun l _ => hterm l, ← Finset.sum_div, Fin.sum_univ_eq_sum_range
    (fun l => (ω ^ k) ^ l) q]
  by_cases hd : q ∣ k
  · have h1 : ω ^ k = 1 := (hω.pow_eq_one_iff_dvd k).mpr hd
    simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, div_self hqC]
    have := (dvd_iff q ((a : ℕ) + 1 + ((b : ℕ) + 1)) c (by omega) (by omega) (by omega)).mp hd
    simp only [Tz]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by
      rcases this with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [Nat.mod_eq_of_lt h2]; exact h3
      · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]; exact h3))]
    simp
  · have h1 : ω ^ k ≠ 1 := fun h => hd ((hω.pow_eq_one_iff_dvd k).mp h)
    have h2 : (ω ^ k) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div, zero_div]
    simp only [Tz]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by
      intro h3
      apply hd
      apply (dvd_iff q ((a : ℕ) + 1 + ((b : ℕ) + 1)) c (by omega) (by omega) (by omega)).mpr
      by_cases h4 : (a : ℕ) + 1 + ((b : ℕ) + 1) < q
      · rw [Nat.mod_eq_of_lt h4] at h3; exact Or.inl ⟨h4, h3⟩
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h3
        exact Or.inr ⟨by omega, h3⟩))]
    simp

theorem borderRank_cast3 {m m' : ℕ} (h : m = m') (T : Tensor m m m ℂ) :
    borderRank (fun a b c => T (Fin.cast h.symm a) (Fin.cast h.symm b) (Fin.cast h.symm c) :
      Tensor m' m' m' ℂ) = borderRank T := by
  subst h
  rfl

theorem main (q : ℕ) (h_q : 4 ≤ q) :
    OpenTanuki.bilinearBorderRank (Catalogue.nortonHammingProduct 1 q 1 ℂ) = (q) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  have hdim : Nat.choose 1 1 * (q - 1) ^ 1 = q - 1 := by simp
  rw [← borderRank_cast3 hdim]
  have e : (fun a b c => NortonAlgebrasHammingGraphs.tensor 1 q 1 ℂ (Fin.cast hdim.symm a)
      (Fin.cast hdim.symm b) (Fin.cast hdim.symm c)) = fun i j o => ((Tz q i j o : ℤ) : ℂ) := by
    funext a b c
    rw [tensor_val]
    rfl
  rw [e]
  exact le_antisymm (upper q h_q) (lower q h_q)

end NortonAlgebrasHammingGraphs.R004513