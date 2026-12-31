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

/-! The Norton algebra `N(H(n, q), V_1)` has tensor rank at most `nq` over `ℂ`. A word of weight `1`
has exactly one nonzero letter, and `χ_a ⋆ χ_b` is nonzero only when the nonzero letters of `a` and
`b` sit at the same position `p`, where the product is that of the cyclic group algebra of `ℤ/q`
restricted to the nonzero letters. For each position, the discrete Fourier transform at a
primitive `q`-th root of unity gives `q` products, so the tensor rank is at most `nq`. -/

namespace NortonAlgebrasHammingGraphs.R004518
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

theorem words_zero (q : ℕ) : ∀ n, words q n 0 = [List.replicate n 0] := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, List.replicate_succ]

/-- A word of weight `1` has exactly one nonzero letter. -/
theorem words_one_pos (q : ℕ) : ∀ (n : ℕ) (w : List ℕ), w ∈ words q n 1 →
    ∃ p < n, w.getD p 0 ≠ 0 ∧ ∀ t, t ≠ p → w.getD t 0 = 0 := by
  intro n
  induction n with
  | zero => intro w hw; simp [words] at hw
  | succ n ih =>
    intro w hw
    simp only [words, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range', words_zero,
      List.mem_singleton] at hw
    rcases hw with ⟨v, hv, rfl⟩ | ⟨a, ⟨k, hk, rfl⟩, v, rfl, rfl⟩
    · obtain ⟨p, hp, h1, h2⟩ := ih v hv
      refine ⟨p + 1, by omega, by simpa using h1, fun t ht => ?_⟩
      cases t with
      | zero => simp
      | succ t => simpa using h2 t (by omega)
    · refine ⟨0, by omega, by simp, fun t ht => ?_⟩
      cases t with
      | zero => exact absurd rfl ht
      | succ t => simp

theorem word_one (n q : ℕ) (x : Fin (n.choose 1 * (q - 1) ^ 1)) :
    ∃ p < n, (word n q 1 x).getD p 0 ≠ 0 ∧ ∀ t, t ≠ p → (word n q 1 x).getD t 0 = 0 := by
  have hx : (x : ℕ) < (words q n 1).length := by rw [length_words]; exact x.isLt
  apply words_one_pos q n
  simp only [word]
  rw [List.getD_eq_getElem _ _ hx]
  exact List.getElem_mem hx

theorem letter_lt (n q i : ℕ) (hq : 1 ≤ q) (x : Fin (n.choose i * (q - 1) ^ i)) (t : ℕ) :
    (word n q i x).getD t 0 < q := by
  obtain ⟨h1, h2, -⟩ := word_prop n q i hq x
  by_cases ht : t < (word n q i x).length
  · rw [List.getD_eq_getElem _ _ ht]; exact h2 _ (List.getElem_mem ht)
  · rw [List.getD_eq_default _ _ (by omega)]; omega

theorem rank_le1 (n q : ℕ) (hq : 4 ≤ q) :
    tensorRank (NortonAlgebrasHammingGraphs.tensor n q 1 ℂ) ≤ n * q := by
  have hq0 : q ≠ 0 := by omega
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / q) with hω_def
  have hω : IsPrimitiveRoot ω q := Complex.isPrimitiveRoot_exp q hq0
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  clear_value ω
  refine tensorRank_le
    { a := fun t x => if (word n q 1 x).getD (finProdFinEquiv.symm t).1 0 ≠ 0 then
        ω ^ (((finProdFinEquiv.symm t).2 : ℕ) * (word n q 1 x).getD (finProdFinEquiv.symm t).1 0) else 0
      b := fun t y => if (word n q 1 y).getD (finProdFinEquiv.symm t).1 0 ≠ 0 then
        ω ^ (((finProdFinEquiv.symm t).2 : ℕ) * (word n q 1 y).getD (finProdFinEquiv.symm t).1 0) else 0
      c := fun t z => if (word n q 1 z).getD (finProdFinEquiv.symm t).1 0 ≠ 0 then
        ω ^ (((finProdFinEquiv.symm t).2 : ℕ) * (q - (word n q 1 z).getD (finProdFinEquiv.symm t).1 0)) / q
        else 0
      coefficients := fun x y z => ?_ }
  obtain ⟨px, hpx, hx1, hx2⟩ := word_one n q x
  obtain ⟨py, hpy, hy1, hy2⟩ := word_one n q y
  obtain ⟨pz, hpz, hz1, hz2⟩ := word_one n q z
  obtain ⟨hxl, -, -⟩ := word_prop n q 1 (by omega) x
  obtain ⟨hyl, -, -⟩ := word_prop n q 1 (by omega) y
  obtain ⟨hzl, -, hzw⟩ := word_prop n q 1 (by omega) z
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨px, hpx⟩ : Fin n)]
  · simp only [hx1, ne_eq, not_false_eq_true, ↓reduceIte]
    set X := (word n q 1 x).getD px 0 with hXd
    set Y := (word n q 1 y).getD px 0 with hYd
    set Z := (word n q 1 z).getD px 0 with hZd
    have hX := letter_lt n q 1 (by omega) x px
    have hY := letter_lt n q 1 (by omega) y px
    have hZ := letter_lt n q 1 (by omega) z px
    have hsum : ∀ l : Fin q, ω ^ ((l : ℕ) * X) * (if Y ≠ 0 then ω ^ ((l : ℕ) * Y) else 0) *
        (if Z ≠ 0 then ω ^ ((l : ℕ) * (q - Z)) / q else 0) =
        if Y ≠ 0 ∧ Z ≠ 0 then (ω ^ (X + Y + (q - Z))) ^ (l : ℕ) / q else 0 := by
      intro l
      by_cases h1 : Y ≠ 0
      · by_cases h2 : Z ≠ 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
            ite_eq_left_of_eq_true _ _ (eq_true (show Y ≠ 0 ∧ Z ≠ 0 from ⟨h1, h2⟩)), mul_div_assoc',
            ← pow_add, ← pow_add, ← pow_mul]
          congr 2
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero,
            ite_eq_right_of_eq_false _ _ (eq_false (show ¬(Y ≠ 0 ∧ Z ≠ 0) from fun h => h2 h.2))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), mul_zero, zero_mul,
          ite_eq_right_of_eq_false _ _ (eq_false (show ¬(Y ≠ 0 ∧ Z ≠ 0) from fun h => h1 h.1))]
    rw [Finset.sum_congr rfl fun l _ => hsum l]
    have hiff : add q (word n q 1 x) (word n q 1 y) = word n q 1 z ↔ (Y ≠ 0 ∧ Z ≠ 0 ∧ (X + Y) % q = Z) := by
      rw [add_eq_iff n q _ _ _ hxl hyl hzl]
      constructor
      · intro h
        have hp := h ⟨px, hpx⟩
        simp only at hp
        rw [← hXd, ← hYd, ← hZd] at hp
        by_cases hYz : Y = 0
        · exfalso
          have hpz' : pz = px := by
            by_contra hne
            have := hz2 px (Ne.symm hne)
            rw [hYz, add_zero, Nat.mod_eq_of_lt hX] at hp
            exact hx1 (hp.trans (hZd.trans this))
          have hne : py ≠ px := fun e => hy1 (e ▸ hYz)
          have h2 := h ⟨py, hpy⟩
          simp only [hx2 py hne, zero_add, Nat.mod_eq_of_lt (letter_lt n q 1 (by omega) y py)] at h2
          exact hy1 (h2.trans (hz2 py (by omega)))
        · refine ⟨hYz, ?_, hp⟩
          intro hZz
          have hne : pz ≠ px := fun e => hz1 (e ▸ hZz)
          have h2 := h ⟨pz, hpz⟩
          simp only [hx2 pz hne, zero_add] at h2
          have hyz : py = px := by
            by_contra hne'
            exact hYz (hy2 px (Ne.symm hne'))
          rw [hy2 pz (by omega), Nat.zero_mod] at h2
          exact hz1 h2.symm
      · rintro ⟨hYz, hZz, hXYZ⟩ t
        have hyp : py = px := by by_contra hne; exact hYz (hy2 px (Ne.symm hne))
        have hzp : pz = px := by by_contra hne; exact hZz (hz2 px (Ne.symm hne))
        by_cases ht : (t : ℕ) = px
        · rw [ht]; exact hXYZ
        · rw [hx2 t ht, hy2 t (by omega), hz2 t (by omega)]
          simp
    simp only [NortonAlgebrasHammingGraphs.tensor]
    by_cases hc : Y ≠ 0 ∧ Z ≠ 0
    · simp only [eq_true hc, ↓reduceIte]
      rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun l => (ω ^ (X + Y + (q - Z))) ^ l) q]
      by_cases hd : q ∣ X + Y + (q - Z)
      · have hm : (X + Y) % q = Z := (dvd_iff q (X + Y) Z (by omega) (by omega) hZ).mp hd
        have h1 : ω ^ (X + Y + (q - Z)) = 1 := (hω.pow_eq_one_iff_dvd _).mpr hd
        have hA : add q (word n q 1 x) (word n q 1 y) = word n q 1 z := hiff.mpr ⟨hc.1, hc.2, hm⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hA]; exact hzw, hA⟩)]
        simp [h1, hqC]
      · have h1 : ω ^ (X + Y + (q - Z)) ≠ 1 := fun h' => hd ((hω.pow_eq_one_iff_dvd _).mp h')
        have h2 : (ω ^ (X + Y + (q - Z))) ^ q = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
        rw [geom_sum_eq h1, h2, sub_self, zero_div, zero_div]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬(weight (add q (word n q 1 x) (word n q 1 y)) = 1 ∧
          add q (word n q 1 x) (word n q 1 y) = word n q 1 z) from fun h' => hd ((dvd_iff q (X + Y) Z
            (by omega) (by omega) hZ).mpr (hiff.mp h'.2).2.2)))]
    · simp only [eq_false hc, ↓reduceIte]
      rw [Finset.sum_const_zero, ite_eq_right_of_eq_false _ _ (eq_false (show
        ¬(weight (add q (word n q 1 x) (word n q 1 y)) = 1 ∧
          add q (word n q 1 x) (word n q 1 y) = word n q 1 z) from fun h' =>
        hc ⟨(hiff.mp h'.2).1, (hiff.mp h'.2).2.1⟩))]
  · intro p _ hp
    have : (word n q 1 x).getD p 0 = 0 := hx2 p (fun e => hp (Fin.ext e))
    simp only [this, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  · simp

theorem main (n q : ℕ) (h_q : 4 ≤ q) :
    OpenTanuki.bilinearRank (Catalogue.nortonHammingProduct n q 1 ℂ) ≤ (n * q) := by
  rw [show OpenTanuki.bilinearRank (Catalogue.nortonHammingProduct n q 1 ℂ) =
      tensorRank (NortonAlgebrasHammingGraphs.tensor n q 1 ℂ) from
    OpenTanuki.Phase1.algebraRank_structAlg _]
  exact rank_le1 n q h_q

end NortonAlgebrasHammingGraphs.R004518