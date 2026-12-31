import Catalogue.NortonAlgebrasHammingGraphs
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD

/-! The Norton algebra `N(H(n, q), V_i)` has tensor rank at most `q^n` over `ℂ`. Its product
`χ_a ⋆ χ_b = χ_{a+b}` for `wt(a + b) = i` is the restriction of the multiplication of the group algebra
of `(ℤ/q)^n` to the characters of weight `i`. The discrete Fourier transform at a primitive `q`-th root
of unity `ω` diagonalizes the group algebra: `∑_l ω^{⟨l, a⟩} ω^{⟨l, b⟩} ω^{-⟨l, c⟩} = q^n [a + b = c]`,
so the restriction has tensor rank at most `q^n`. -/

namespace NortonAlgebrasHammingGraphs.R004514
open OpenTanuki Catalogue NortonAlgebrasHammingGraphs

/-- Every word of `words q n i` has length `n`, letters below `q`, and weight `i`. -/
theorem words_prop (q : ℕ) (hq : 1 ≤ q) : ∀ (n i : ℕ) (w : List ℕ), w ∈ words q n i →
    w.length = n ∧ (∀ s ∈ w, s < q) ∧ weight w = i := by
  intro n
  induction n with
  | zero =>
    intro i w hw
    cases i with
    | zero => simp [words] at hw; subst hw; simp [weight]
    | succ i => simp [words] at hw
  | succ n ih =>
    intro i w hw
    cases i with
    | zero =>
      simp only [words, List.mem_map] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      obtain ⟨h1, h2, h3⟩ := ih 0 v hv
      refine ⟨by simp [h1], ?_, ?_⟩
      · intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · omega
        · exact h2 s hs
      · simpa [weight] using h3
    | succ i =>
      simp only [words, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range'] at hw
      rcases hw with ⟨v, hv, rfl⟩ | ⟨a, ⟨ha1, ha2⟩, v, hv, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := ih (i + 1) v hv
        refine ⟨by simp [h1], ?_, ?_⟩
        · intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hs
          · omega
          · exact h2 s hs
        · simpa [weight] using h3
      · obtain ⟨h1, h2, h3⟩ := ih i v hv
        refine ⟨by simp [h1], ?_, ?_⟩
        · intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hs
          · omega
          · exact h2 s hs
        · have ha : a ≠ 0 := by omega
          simp only [weight] at h3 ⊢
          simp only [List.filter_cons, ha, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
            List.length_cons, h3]

theorem word_prop (n q i : ℕ) (hq : 1 ≤ q) (x : Fin (n.choose i * (q - 1) ^ i)) :
    (word n q i x).length = n ∧ (∀ s ∈ word n q i x, s < q) ∧ weight (word n q i x) = i := by
  have hx : (x : ℕ) < (words q n i).length := by rw [length_words]; exact x.isLt
  apply words_prop q hq n i
  simp only [word]
  rw [List.getD_eq_getElem _ _ hx]
  exact List.getElem_mem hx

theorem dvd_iff (q s v : ℕ) (hq : 1 ≤ q) (hs : s < 2 * q) (hv : v < q) :
    q ∣ s + (q - v) ↔ s % q = v := by
  have hmod : s % q = if s < q then s else s - q := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  constructor
  · rintro ⟨m, hm⟩
    have h1 : m < 3 := by
      by_contra h
      have : q * 3 ≤ q * m := Nat.mul_le_mul_left q (by omega)
      omega
    interval_cases m <;> split_ifs <;> omega
  · intro h
    split_ifs at h with h'
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩

theorem add_eq_iff (n q : ℕ) (wa wb wc : List ℕ) (ha : wa.length = n) (hb : wb.length = n)
    (hc : wc.length = n) :
    add q wa wb = wc ↔ ∀ t : Fin n, (wa.getD t 0 + wb.getD t 0) % q = wc.getD t 0 := by
  constructor
  · intro h t
    rw [← h]
    simp only [add]
    rw [List.getD_eq_getElem (List.zipWith (fun s t => (s + t) % q) wa wb) 0 (by simp [ha, hb]),
      List.getElem_zipWith, List.getD_eq_getElem wa 0 (by omega), List.getD_eq_getElem wb 0 (by omega)]
  · intro h
    apply List.ext_getElem (by simp [add, ha, hb, hc])
    intro t h1 h2
    have := h ⟨t, by omega⟩
    simp only [add, List.getElem_zipWith]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega)] at this
    exact this

theorem rank_le (n q i : ℕ) (hq : 3 ≤ q) :
    tensorRank (NortonAlgebrasHammingGraphs.tensor n q i ℂ) ≤ q ^ n := by
  have hq0 : q ≠ 0 := by omega
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / q) with hω_def
  have hω : IsPrimitiveRoot ω q := Complex.isPrimitiveRoot_exp q hq0
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  refine tensorRank_le
    { a := fun l x => ω ^ (∑ t : Fin n, ((finFunctionFinEquiv.symm l t : ℕ) * (word n q i x).getD t 0))
      b := fun l y => ω ^ (∑ t : Fin n, ((finFunctionFinEquiv.symm l t : ℕ) * (word n q i y).getD t 0))
      c := fun l z => ω ^ (∑ t : Fin n, ((finFunctionFinEquiv.symm l t : ℕ) * (q - (word n q i z).getD t 0))) /
        (q : ℂ) ^ n
      coefficients := fun x y z => ?_ }
  obtain ⟨hx1, hx2, hx3⟩ := word_prop n q i (by omega) x
  obtain ⟨hy1, hy2, hy3⟩ := word_prop n q i (by omega) y
  obtain ⟨hz1, hz2, hz3⟩ := word_prop n q i (by omega) z
  set d : Fin n → ℕ := fun t => (word n q i x).getD t 0 + (word n q i y).getD t 0 + (q - (word n q i z).getD t 0) with hd
  have hterm : ∀ L : Fin n → Fin q,
      ω ^ (∑ t : Fin n, ((L t : ℕ) * (word n q i x).getD t 0)) * ω ^ (∑ t : Fin n, ((L t : ℕ) * (word n q i y).getD t 0)) *
        (ω ^ (∑ t : Fin n, ((L t : ℕ) * (q - (word n q i z).getD t 0))) / (q : ℂ) ^ n) =
      (∏ t : Fin n, (ω ^ d t) ^ (L t : ℕ)) / (q : ℂ) ^ n := by
    intro L
    rw [mul_div_assoc', ← pow_add, ← pow_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [← Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← pow_mul]
    congr 1
    simp only [hd]
    ring
  rw [← finFunctionFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl fun L _ => hterm L, ← Finset.sum_div]
  rw [← Fintype.prod_sum (fun t (s : Fin q) => (ω ^ d t) ^ (s : ℕ))]
  have hgeom : ∀ t : Fin n, ∑ s : Fin q, (ω ^ d t) ^ (s : ℕ) = if q ∣ d t then (q : ℂ) else 0 := by
    intro t
    rw [Fin.sum_univ_eq_sum_range (fun s => (ω ^ d t) ^ s) q]
    split_ifs with h
    · have h1 : ω ^ d t = 1 := (hω.pow_eq_one_iff_dvd _).mpr h
      simp [h1]
    · have h1 : ω ^ d t ≠ 1 := fun h' => h ((hω.pow_eq_one_iff_dvd _).mp h')
      have h2 : (ω ^ d t) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      rw [geom_sum_eq h1, h2, sub_self, zero_div]
  simp only [hgeom, Finset.prod_ite_zero, Finset.mem_univ, true_implies, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hiff : (∀ t : Fin n, q ∣ d t) ↔ add q (word n q i x) (word n q i y) = word n q i z := by
    rw [add_eq_iff n q _ _ _ hx1 hy1 hz1]
    refine forall_congr' fun t => ?_
    have hxt : (word n q i x).getD t 0 < q := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hx2 _ (List.getElem_mem _)
    have hyt : (word n q i y).getD t 0 < q := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hy2 _ (List.getElem_mem _)
    have hzt : (word n q i z).getD t 0 < q := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hz2 _ (List.getElem_mem _)
    simp only [hd]
    exact dvd_iff q _ _ (by omega) (by omega) hzt
  simp only [NortonAlgebrasHammingGraphs.tensor]
  by_cases h : add q (word n q i x) (word n q i y) = word n q i z
  · have h' : weight (add q (word n q i x) (word n q i y)) = i := by rw [h]; exact hz3
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h', h⟩), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
      div_self (pow_ne_zero n hqC)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h h'.2)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hiff.mp h'))), zero_div]

theorem main (n q i : ℕ) (h_q : 3 ≤ q) :
    OpenTanuki.bilinearRank (Catalogue.nortonHammingProduct n q i ℂ) ≤ (q ^ n) := by
  rw [show OpenTanuki.bilinearRank (Catalogue.nortonHammingProduct n q i ℂ) =
      tensorRank (NortonAlgebrasHammingGraphs.tensor n q i ℂ) from
    OpenTanuki.Phase1.algebraRank_structAlg _]
  exact rank_le n q i h_q

end NortonAlgebrasHammingGraphs.R004514