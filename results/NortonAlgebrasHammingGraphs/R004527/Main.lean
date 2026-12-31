import Catalogue.NortonAlgebrasHammingGraphs
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Bilinear.NaiveBounds

namespace NortonAlgebrasHammingGraphs.R004527
open OpenTanuki Catalogue

/-! In the basis of characters of `N(H(n, 2), V_2)`, indexed by the binary words of weight two
(their supports are the 2-subsets of the `n` positions), `χ_A ⋆ χ_B = χ_C` exactly when the
supports satisfy `A ∆ B = C`, that is when `A`, `B`, `C` are the three 2-subsets of a 3-subset
`τ`. For each `τ` the symmetric tensor `∑_σ e_σ(1) ⊗ e_σ(2) ⊗ e_σ(3)` on its three 2-subsets is
`(1/4)(w_0^⊗3 - w_1^⊗3 - w_2^⊗3 - w_3^⊗3)` with `w_0 = e_1 + e_2 + e_3` and `w_m` the same with
`e_m` negated, so four products per triple suffice when `2 ≠ 0`. -/

open Catalogue.NortonAlgebrasHammingGraphs (weight add word tensor)

/-- Every word of `words 2 n i` has length `n`, letters below `2`, and weight `i`. -/
theorem words_prop : ∀ (n i : ℕ) (w : List ℕ), w ∈ NortonAlgebrasHammingGraphs.words 2 n i →
    w.length = n ∧ (∀ s ∈ w, s < 2) ∧ weight w = i := by
  intro n
  induction n with
  | zero =>
    intro i w hw
    cases i with
    | zero => simp [NortonAlgebrasHammingGraphs.words] at hw; subst hw; simp [weight]
    | succ i => simp [NortonAlgebrasHammingGraphs.words] at hw
  | succ n ih =>
    intro i w hw
    cases i with
    | zero =>
      simp only [NortonAlgebrasHammingGraphs.words, List.mem_map] at hw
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
      simp only [NortonAlgebrasHammingGraphs.words, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range'] at hw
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

/-- The support of a word: the positions of its nonzero letters. -/
def supp (w : List ℕ) : Finset ℕ := (Finset.range w.length).filter fun t => w.getD t 0 ≠ 0

theorem card_supp (w : List ℕ) : (supp w).card = weight w := by
  induction w with
  | nil => simp [supp, weight]
  | cons x w ih =>
    simp only [supp, weight, List.length_cons, Finset.card_filter] at ih ⊢
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    by_cases hx : x = 0 <;> simp [hx]

theorem getD_supp (w : List ℕ) (hw : ∀ s ∈ w, s < 2) (t : ℕ) :
    w.getD t 0 = if t ∈ supp w then 1 else 0 := by
  simp only [supp, Finset.mem_filter, Finset.mem_range]
  by_cases ht : t < w.length
  · have h := hw _ (List.getElem_mem ht)
    rw [List.getD_eq_getElem _ _ ht]
    split_ifs with h1 <;> omega
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [ht]

theorem eq_of_supp {n : ℕ} {A B : List ℕ} (hA : A.length = n ∧ ∀ s ∈ A, s < 2)
    (hB : B.length = n ∧ ∀ s ∈ B, s < 2) (h : supp A = supp B) : A = B := by
  apply List.ext_getElem (by rw [hA.1, hB.1])
  intro t h1 h2
  have e1 := getD_supp A hA.2 t
  have e2 := getD_supp B hB.2 t
  rw [List.getD_eq_getElem _ _ h1] at e1
  rw [List.getD_eq_getElem _ _ h2] at e2
  rw [e1, e2, h]

theorem add_valid {n : ℕ} {A B : List ℕ} (hA : A.length = n ∧ ∀ s ∈ A, s < 2)
    (hB : B.length = n ∧ ∀ s ∈ B, s < 2) :
    (add 2 A B).length = n ∧ ∀ s ∈ add 2 A B, s < 2 := by
  refine ⟨by simp [add, hA.1, hB.1], fun s hs => ?_⟩
  simp only [add, List.mem_iff_getElem, List.getElem_zipWith] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  omega

theorem supp_add {n : ℕ} {A B : List ℕ} (hA : A.length = n ∧ ∀ s ∈ A, s < 2)
    (hB : B.length = n ∧ ∀ s ∈ B, s < 2) : supp (add 2 A B) = symmDiff (supp A) (supp B) := by
  ext t
  rw [Finset.mem_symmDiff]
  have hl : (add 2 A B).length = n := (add_valid hA hB).1
  simp only [supp, Finset.mem_filter, Finset.mem_range, hl, hA.1, hB.1]
  by_cases ht : t < n
  · have ha := hA.2 _ (List.getElem_mem (show t < A.length by omega))
    have hb := hB.2 _ (List.getElem_mem (show t < B.length by omega))
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega)]
    simp only [add, List.getElem_zipWith]
    constructor
    · rintro ⟨-, h⟩
      omega
    · intro h
      refine ⟨ht, ?_⟩
      omega
  · simp [ht]

theorem word_valid (n : ℕ) (a : Fin (n.choose 2 * (2 - 1) ^ 2)) :
    ((word n 2 2 a).length = n ∧ ∀ s ∈ word n 2 2 a, s < 2) ∧ (supp (word n 2 2 a)).card = 2 := by
  have ha : (a : ℕ) < (NortonAlgebrasHammingGraphs.words 2 n 2).length := by
    rw [NortonAlgebrasHammingGraphs.length_words]; exact a.isLt
  have hm : word n 2 2 a ∈ NortonAlgebrasHammingGraphs.words 2 n 2 := by
    simp only [word]
    rw [List.getD_eq_getElem _ _ ha]
    exact List.getElem_mem ha
  obtain ⟨h1, h2, h3⟩ := words_prop n 2 _ hm
  exact ⟨⟨h1, h2⟩, by rw [card_supp, h3]⟩

theorem tensor_supp (n : ℕ) (F : Type*) [Field F] (a b c : Fin (n.choose 2 * (2 - 1) ^ 2)) :
    tensor n 2 2 F a b c = if symmDiff (supp (word n 2 2 a)) (supp (word n 2 2 b)) =
      supp (word n 2 2 c) then 1 else 0 := by
  obtain ⟨hA, -⟩ := word_valid n a
  obtain ⟨hB, -⟩ := word_valid n b
  obtain ⟨hC, hC2⟩ := word_valid n c
  simp only [tensor]
  congr 1
  apply propext
  constructor
  · rintro ⟨-, h⟩
    rw [← h, supp_add hA hB]
  · intro h
    have he : add 2 (word n 2 2 a) (word n 2 2 b) = word n 2 2 c :=
      eq_of_supp (add_valid hA hB) hC (by rw [supp_add hA hB, h])
    refine ⟨?_, he⟩
    rw [he, ← card_supp, hC2]

/-- The signs of the four products of a triple: `none` keeps every subset, `some p` negates the
subset that omits `p`. -/
def eps (K : Type*) [Field K] (o : Option ℕ) (m : ℕ) : K :=
  match o with
  | none => 1
  | some p => if p = m then -1 else 1

/-- The weights `1/4` and `-1/4` of the four products. -/
noncomputable def kap (K : Type*) [Field K] (o : Option ℕ) : K :=
  match o with
  | none => 1 / 4
  | some _ => -(1 / 4)

/-- The signed indicator of the subset `S` among the subsets `τ \ {m}`. -/
def Fs (K : Type*) [Field K] (o : Option ℕ) (τ S : Finset ℕ) : K :=
  ∑ m ∈ τ, eps K o m * (if S = τ.erase m then 1 else 0)

theorem Fs_erase (K : Type*) [Field K] (o : Option ℕ) (τ : Finset ℕ) (m : ℕ) (hm : m ∈ τ) :
    Fs K o τ (τ.erase m) = eps K o m := by
  unfold Fs
  rw [Finset.sum_eq_single m]
  · simp
  · intro m' hm' hne
    have hne' : ¬ (τ.erase m = τ.erase m') := by
      rw [Finset.erase_inj τ hm]; exact fun h => hne h.symm
    simp only [hne', ↓reduceIte, mul_zero]
  · intro h; exact absurd hm h

theorem Fs_not_subset (K : Type*) [Field K] (o : Option ℕ) (τ S : Finset ℕ) (h : ¬ S ⊆ τ) :
    Fs K o τ S = 0 := by
  unfold Fs
  refine Finset.sum_eq_zero fun m _ => ?_
  have hS' : ¬ (S = τ.erase m) := fun hS => h (by rw [hS]; exact Finset.erase_subset m τ)
  simp only [hS', ↓reduceIte, mul_zero]

/-- The four products of a triple reproduce the symmetric tensor of the triple. -/
theorem sum_signs (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (τ : Finset ℕ) (hτ : τ.card = 3)
    (m1 m2 m3 : ℕ) (h1 : m1 ∈ τ) (h2' : m2 ∈ τ) (h3 : m3 ∈ τ) :
    ∑ o ∈ insert none (τ.image some), kap K o * eps K o m1 * eps K o m2 * eps K o m3 =
      if m1 ≠ m2 ∧ m2 ≠ m3 ∧ m1 ≠ m3 then 1 else 0 := by
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hτ
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  rw [Finset.sum_insert (by simp), Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_insert (by simp [hqr]), Finset.sum_singleton]
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2' h3
  rcases h1 with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl <;>
    simp [kap, eps, hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm] <;>
    field_simp <;> norm_num

theorem symmDiff_erase (τ : Finset ℕ) (hτ : τ.card = 3) (m1 m2 m3 : ℕ) (h1 : m1 ∈ τ)
    (h2 : m2 ∈ τ) (h3 : m3 ∈ τ) :
    symmDiff (τ.erase m1) (τ.erase m2) = τ.erase m3 ↔ m1 ≠ m2 ∧ m2 ≠ m3 ∧ m1 ≠ m3 := by
  have hc3 : (τ.erase m3).card = 2 := by rw [Finset.card_erase_of_mem h3, hτ]
  by_cases h12 : m1 = m2
  · subst h12
    simp only [symmDiff_self, Finset.bot_eq_empty, ne_eq, not_true_eq_false, false_and,
      iff_false]
    intro h
    rw [← h] at hc3
    simp at hc3
  · have hsd : symmDiff (τ.erase m1) (τ.erase m2) = {m1, m2} := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨⟨hx1, hx⟩, hn⟩ | ⟨⟨hx2, hx⟩, hn⟩)
        · right; by_contra hc; exact hn ⟨hc, hx⟩
        · left; by_contra hc; exact hn ⟨hc, hx⟩
      · rintro (rfl | rfl)
        · right; exact ⟨⟨Ne.symm h12 |> fun h => fun e => h12 e, h1⟩, fun h => h.1 rfl⟩
        · left; exact ⟨⟨fun e => h12 e.symm, h2⟩, fun h => h.1 rfl⟩
    rw [hsd]
    constructor
    · intro h
      refine ⟨h12, ?_, ?_⟩
      · intro e; subst e
        have : m2 ∈ τ.erase m2 := by rw [← h]; simp
        simp at this
      · intro e; subst e
        have : m1 ∈ τ.erase m1 := by rw [← h]; simp
        simp at this
    · rintro ⟨-, h23, h13⟩
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨by rintro rfl; exact h13 rfl, h1⟩
        · exact Finset.mem_erase.mpr ⟨by rintro rfl; exact h23 rfl, h2⟩
      · rw [hc3, Finset.card_pair h12]

theorem exists_erase (τ S : Finset ℕ) (hτ : τ.card = 3) (hS : S.card = 2) (h : S ⊆ τ) :
    ∃ m ∈ τ, S = τ.erase m := by
  have hc : (τ \ S).card = 1 := by rw [Finset.card_sdiff_of_subset h, hτ, hS]
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hc
  have hmt : m ∈ τ \ S := by rw [hm]; exact Finset.mem_singleton_self m
  rw [Finset.mem_sdiff] at hmt
  refine ⟨m, hmt.1, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    exact Finset.mem_erase.mpr ⟨fun e => hmt.2 (e ▸ hx), h hx⟩
  · rw [Finset.card_erase_of_mem hmt.1, hτ, hS]

theorem card_union_of_symmDiff (S1 S2 S3 : Finset ℕ) (h1 : S1.card = 2) (h2 : S2.card = 2)
    (h3 : S3.card = 2) (h : symmDiff S1 S2 = S3) : (S1 ∪ S2).card = 3 := by
  have hd : (symmDiff S1 S2).card = (S1 \ S2).card + (S2 \ S1).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have e1 := Finset.card_sdiff_add_card_inter S1 S2
  have e2 := Finset.card_sdiff_add_card_inter S2 S1
  have e3 := Finset.card_union_add_card_inter S1 S2
  rw [Finset.inter_comm] at e2
  rw [h, h3] at hd
  omega

/-- The combinatorial identity behind the decomposition: summing the four signed products over
the triples gives `1` exactly when `S1 + S2 = S3`. -/
theorem triple_sum (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) (S1 S2 S3 : Finset ℕ)
    (h1 : S1.card = 2) (h2' : S2.card = 2) (h3 : S3.card = 2) (hs1 : S1 ⊆ Finset.range n)
    (hs2 : S2 ⊆ Finset.range n) :
    ∑ τ ∈ (Finset.range n).powersetCard 3, ∑ o ∈ insert none (τ.image some),
      kap K o * Fs K o τ S1 * Fs K o τ S2 * Fs K o τ S3 =
        if symmDiff S1 S2 = S3 then 1 else 0 := by
  classical
  have key : ∀ τ ∈ (Finset.range n).powersetCard 3, (∑ o ∈ insert none (τ.image some),
      kap K o * Fs K o τ S1 * Fs K o τ S2 * Fs K o τ S3) =
        if S1 ⊆ τ ∧ S2 ⊆ τ ∧ S3 ⊆ τ then (if symmDiff S1 S2 = S3 then 1 else 0) else 0 := by
    intro τ hτ
    have hc := (Finset.mem_powersetCard.mp hτ).2
    by_cases hsub : S1 ⊆ τ ∧ S2 ⊆ τ ∧ S3 ⊆ τ
    · obtain ⟨m1, hm1, e1⟩ := exists_erase τ S1 hc h1 hsub.1
      obtain ⟨m2, hm2, e2⟩ := exists_erase τ S2 hc h2' hsub.2.1
      obtain ⟨m3, hm3, e3⟩ := exists_erase τ S3 hc h3 hsub.2.2
      simp only [hsub, and_self, ↓reduceIte]
      rw [e1, e2, e3]
      simp only [symmDiff_erase τ hc m1 m2 m3 hm1 hm2 hm3]
      rw [← sum_signs K h2 τ hc m1 m2 m3 hm1 hm2 hm3]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Fs_erase K o τ m1 hm1, Fs_erase K o τ m2 hm2, Fs_erase K o τ m3 hm3]
    · simp only [hsub, ↓reduceIte]
      refine Finset.sum_eq_zero fun o _ => ?_
      simp only [not_and_or] at hsub
      rcases hsub with h | h | h
      · rw [Fs_not_subset K o τ S1 h]; ring
      · rw [Fs_not_subset K o τ S2 h]; ring
      · rw [Fs_not_subset K o τ S3 h]; ring
  rw [Finset.sum_congr rfl key]
  by_cases hΔ : symmDiff S1 S2 = S3
  · simp only [hΔ, ↓reduceIte]
    rw [Finset.sum_boole]
    have hU := card_union_of_symmDiff S1 S2 S3 h1 h2' h3 hΔ
    have h3U : S3 ⊆ S1 ∪ S2 := hΔ ▸ Finset.symmDiff_subset_union
    rw [show ((Finset.range n).powersetCard 3).filter (fun τ => S1 ⊆ τ ∧ S2 ⊆ τ ∧ S3 ⊆ τ) =
        {S1 ∪ S2} from ?_]
    · simp
    ext τ
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, hτ⟩, ha, hb, -⟩
      exact (Finset.eq_of_subset_of_card_le (Finset.union_subset ha hb) (by rw [hτ, hU])).symm
    · rintro rfl
      exact ⟨⟨Finset.union_subset hs1 hs2, hU⟩, Finset.subset_union_left,
        Finset.subset_union_right, h3U⟩
  · simp [hΔ]

/-- The products: a triple `τ` of positions and a sign index `o`. -/
def prods (n : ℕ) : Finset (Σ _ : Finset ℕ, Option ℕ) :=
  ((Finset.range n).powersetCard 3).sigma fun τ => insert none (τ.image some)

theorem card_prods (n : ℕ) : (prods n).card = 4 * n.choose 3 := by
  rw [prods, Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => 4), Finset.sum_const,
    Finset.card_powersetCard, Finset.card_range, smul_eq_mul, mul_comm]
  intro τ hτ
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Option.some_injective _),
    (Finset.mem_powersetCard.mp hτ).2]

/-- The linear form of the product `(τ, o)`. -/
noncomputable def lf (n : ℕ) (K : Type*) [Field K] (t : Σ _ : Finset ℕ, Option ℕ) :
    NortonAlgebrasHammingGraphs n 2 2 K →ₗ[K] K :=
  ∑ a : Fin (n.choose 2 * (2 - 1) ^ 2),
    Fs K t.2 t.1 (supp (word n 2 2 a)) • StructAlg.basis.coord a

theorem lf_apply (n : ℕ) (K : Type*) [Field K] (t : Σ _ : Finset ℕ, Option ℕ)
    (x : NortonAlgebrasHammingGraphs n 2 2 K) :
    lf n K t x = ∑ a : Fin (n.choose 2 * (2 - 1) ^ 2), Fs K t.2 t.1 (supp (word n 2 2 a)) * x a := by
  simp [lf, Module.Basis.coord_apply]

/-- The output vector of the product `(τ, o)`. -/
noncomputable def ov (n : ℕ) (K : Type*) [Field K] (t : Σ _ : Finset ℕ, Option ℕ) :
    NortonAlgebrasHammingGraphs n 2 2 K :=
  fun c => kap K t.2 * Fs K t.2 t.1 (supp (word n 2 2 c))

theorem sum_apply' (n : ℕ) (K : Type*) [Field K] {ι : Type*} (s : Finset ι)
    (f : ι → NortonAlgebrasHammingGraphs n 2 2 K) (o : Fin (n.choose 2 * (2 - 1) ^ 2)) :
    (∑ t ∈ s, f t) o = ∑ t ∈ s, f t o := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, StructAlg.add_apply, ih]

theorem supp_sub (n : ℕ) (a : Fin (n.choose 2 * (2 - 1) ^ 2)) :
    supp (word n 2 2 a) ⊆ Finset.range n := by
  obtain ⟨⟨hl, -⟩, -⟩ := word_valid n a
  intro t ht
  simp only [supp, Finset.mem_filter, Finset.mem_range] at ht ⊢
  omega

theorem product_eq (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (x y : NortonAlgebrasHammingGraphs n 2 2 K) :
    nortonHammingProduct n 2 2 K x y = ∑ t ∈ prods n, (lf n K t x * lf n K t y) • ov n K t := by
  apply StructAlg.ext
  intro c
  rw [nortonHammingProduct, LinearMap.mul_apply', StructAlg.mul_apply, sum_apply']
  simp only [StructAlg.smul_apply, lf_apply, ov]
  have hT : ∀ i j : Fin (n.choose 2 * (2 - 1) ^ 2), tensor n 2 2 K i j c =
      ∑ t ∈ prods n, kap K t.2 * Fs K t.2 t.1 (supp (word n 2 2 i)) *
        Fs K t.2 t.1 (supp (word n 2 2 j)) * Fs K t.2 t.1 (supp (word n 2 2 c)) := by
    intro i j
    rw [tensor_supp, prods, Finset.sum_sigma,
      triple_sum K h2 n _ _ _ (word_valid n i).2 (word_valid n j).2 (word_valid n c).2
        (supp_sub n i) (supp_sub n j)]
  calc ∑ i : Fin (n.choose 2 * (2 - 1) ^ 2), ∑ j : Fin (n.choose 2 * (2 - 1) ^ 2), tensor n 2 2 K i j c * x i * y j
      = ∑ i : Fin (n.choose 2 * (2 - 1) ^ 2), ∑ j : Fin (n.choose 2 * (2 - 1) ^ 2), ∑ t ∈ prods n, kap K t.2 * Fs K t.2 t.1 (supp (word n 2 2 i)) *
          Fs K t.2 t.1 (supp (word n 2 2 j)) * Fs K t.2 t.1 (supp (word n 2 2 c)) * x i * y j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hT, Finset.sum_mul, Finset.sum_mul]
    _ = ∑ i : Fin (n.choose 2 * (2 - 1) ^ 2), ∑ t ∈ prods n, ∑ j : Fin (n.choose 2 * (2 - 1) ^ 2), kap K t.2 * Fs K t.2 t.1 (supp (word n 2 2 i)) *
          Fs K t.2 t.1 (supp (word n 2 2 j)) * Fs K t.2 t.1 (supp (word n 2 2 c)) * x i * y j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ t ∈ prods n, ∑ i : Fin (n.choose 2 * (2 - 1) ^ 2), ∑ j : Fin (n.choose 2 * (2 - 1) ^ 2), kap K t.2 * Fs K t.2 t.1 (supp (word n 2 2 i)) *
          Fs K t.2 t.1 (supp (word n 2 2 j)) * Fs K t.2 t.1 (supp (word n 2 2 c)) * x i * y j :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

theorem rank_le (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    bilinearRank (nortonHammingProduct n 2 2 K) ≤ 4 * n.choose 3 := by
  rw [← card_prods]
  exact bilinearRank_le_card_of_eq_sum (prods n) (lf n K) (lf n K) (ov n K) (product_eq n K h2)

theorem cast_value (n : ℕ) (hn : 3 ≤ n) :
    ((4 * n.choose 3 : ℕ) : ℚ) = 2 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have hd : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
    ring
  rw [hd] at h
  have h' : ((n * (n - 1) * (n - 2) : ℕ) : ℚ) = ((Nat.factorial 3 * n.choose 3 : ℕ) : ℚ) := by
    rw [h]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]
    at h'
  simp only [Nat.factorial, Nat.cast_ofNat] at h'
  push_cast at h' ⊢
  linarith

theorem main (n : ℕ) (h_n : 3 ≤ n) :
    ((OpenTanuki.bilinearBorderRank (Catalogue.nortonHammingProduct n 2 2 ℂ) : ℕ) : ℚ) ≤ (((((2 : ℚ) * (n : ℚ)) * ((n : ℚ) - (1 : ℚ))) * ((n : ℚ) - (2 : ℚ))) / (3 : ℚ)) := by
  have h := (bilinearBorderRank_le_bilinearRank (nortonHammingProduct n 2 2 ℂ)).trans
    (rank_le n ℂ two_ne_zero)
  rw [← cast_value n h_n]
  exact_mod_cast h

end NortonAlgebrasHammingGraphs.R004527