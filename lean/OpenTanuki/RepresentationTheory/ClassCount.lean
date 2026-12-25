import OpenTanuki.RepresentationTheory.ClassCover
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card

/-! The number of conjugacy classes from a cover by conjugates and lower bounds for centralizers.

Let the entries `(c, x)` of a list `E` be codes `x` of conjugates of class representatives `r_c`,
pairwise distinct and at least `|G|` in number, so that `E` lists every element of `G` once
(`sum_eq_of_cover`). If the centralizer of each `r_c` has at least `z_c` elements with
`|G| ≤ z_c n_c`, where `n_c` counts the entries labeled `c`, then the conjugacy class of `r_c` has at
most `|G| / z_c ≤ n_c` elements and contains the `n_c` listed ones, so it consists of them. The
classes of the representatives are then pairwise distinct and cover the group, and `G` has exactly
`k` conjugacy classes (`card_conjClasses_of_cover`). A lower bound for a centralizer is a list of
distinct elements commuting with the representative (`le_card_stabilizer_of_list`). -/

namespace OpenTanuki.RepresentationTheory.ClassCover

variable {G : Type*} [Group G]

/-- A list of distinct elements commuting with `r` bounds the order of the centralizer of `r`, the
stabilizer of `r` under conjugation. -/
theorem le_card_stabilizer_of_list [Finite G] (r : G) (L : List G) (hL : L.Nodup)
    (hc : ∀ x ∈ L, x * r = r * x) : L.length ≤ Nat.card (MulAction.stabilizer (ConjAct G) r) := by
  classical
  let f : L.toFinset → MulAction.stabilizer (ConjAct G) r := fun x => ⟨ConjAct.toConjAct x.1, by
    rw [MulAction.mem_stabilizer_iff, ConjAct.toConjAct_smul,
      hc x.1 (List.mem_toFinset.mp x.2), mul_inv_cancel_right]⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have h' : ConjAct.toConjAct x.1 = ConjAct.toConjAct y.1 :=
      congrArg (fun s : MulAction.stabilizer (ConjAct G) r => (s : ConjAct G)) h
    exact ConjAct.toConjAct.injective h'
  have : Finite (ConjAct G) := Finite.of_equiv G ConjAct.toConjAct.toEquiv
  have h := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hL] at h

omit [Group G] in
/-- The number of indices of a list whose entries have a property is the number of such entries. -/
theorem card_filter_fin_eq_countP {α : Type*} (E : List α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin E.length => p (E.get i)).card = E.countP fun e => p e := by
  rw [Finset.card_filter, ← List.sum_ofFn]
  have h : (List.ofFn fun i : Fin E.length => if p (E.get i) then 1 else 0) =
      E.map fun e => if p e then 1 else 0 := by
    apply List.ext_get (by simp)
    intro n h1 h2
    simp
  rw [h]
  clear h
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih, decide_eq_true_eq]
    split_ifs <;> simp [add_comm]

variable [Fintype G] {k : ℕ}

/-- Let `E` be a list of pairs `(c, x)` in which each `x` is the code of a conjugate of `r_c`, with
pairwise distinct codes and at least `|G|` entries, and let the centralizer of each `r_c` have at
least `z_c` elements with `|G| ≤ z_c n_c`, where `n_c` is the number of entries labeled `c`. Then `G`
has `k` conjugacy classes. -/
theorem card_conjClasses_of_cover (rep : Fin k → G) (code : G → ℕ) (E : List (Fin k × ℕ))
    (hE : ∀ e ∈ E, ∃ g, IsConj (rep e.1) g ∧ code g = e.2)
    (hnodup : (E.map Prod.snd).Nodup) (hcard : Fintype.card G ≤ E.length) (z : Fin k → ℕ)
    (hz : ∀ c, z c ≤ Nat.card (MulAction.stabilizer (ConjAct G) (rep c)))
    (hzn : ∀ c, Fintype.card G ≤ z c * E.countP fun e => e.1 = c) :
    Nat.card (ConjClasses G) = k := by
  classical
  have hw (i : Fin E.length) : ∃ g, IsConj (rep (E.get i).1) g ∧ code g = (E.get i).2 :=
    hE _ (List.get_mem _ _)
  choose w hwconj hwcode using hw
  have hinj : Function.Injective w := by
    intro i j hij
    have hi : (E.map Prod.snd).get ⟨i, by simp⟩ = (E.map Prod.snd).get ⟨j, by simp⟩ := by
      simp only [List.get_eq_getElem, List.getElem_map]
      rw [← List.get_eq_getElem, ← List.get_eq_getElem, ← hwcode i, ← hwcode j, hij]
    have := (List.Nodup.get_inj_iff hnodup).mp hi
    exact Fin.ext (by simpa using this)
  have hle : E.length ≤ Fintype.card G := by simpa using Fintype.card_le_of_injective w hinj
  have hbij : Function.Bijective w :=
    (Fintype.bijective_iff_injective_and_card w).mpr ⟨hinj, by simp [le_antisymm hcard hle]⟩
  -- the listed elements of the class `c`
  let S (c : Fin k) : Finset G :=
    (Finset.univ.filter fun i : Fin E.length => (E.get i).1 = c).image w
  have hScard (c : Fin k) : (S c).card = E.countP fun e => e.1 = c := by
    rw [Finset.card_image_of_injective _ hinj]
    exact card_filter_fin_eq_countP E (fun e => e.1 = c)
  have hSorb (c : Fin k) : (↑(S c) : Set G) ⊆ MulAction.orbit (ConjAct G) (rep c) := by
    intro g hg
    simp only [S, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
      Set.mem_ofPred_eq] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    rw [ConjAct.mem_orbit_conjAct]
    have := hwconj i
    rw [hi] at this
    exact this.symm
  have horb (c : Fin k) : (↑(S c) : Set G) = MulAction.orbit (ConjAct G) (rep c) := by
    have hG : Nat.card (MulAction.orbit (ConjAct G) (rep c)) *
        Nat.card (MulAction.stabilizer (ConjAct G) (rep c)) = Fintype.card G := by
      rw [← Nat.card_prod, Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) (rep c)),
        Nat.card_congr ConjAct.ofConjAct.toEquiv, Nat.card_eq_fintype_card]
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    have h1 := hzn c
    have h2 := hz c
    have hzpos : 0 < z c := by
      rcases Nat.eq_zero_or_pos (z c) with h | h
      · rw [h, zero_mul] at h1; omega
      · exact h
    have hle' : Nat.card (MulAction.orbit (ConjAct G) (rep c)) ≤ (S c).card := by
      rw [hScard]
      by_contra hlt
      push Not at hlt
      have : z c * (E.countP fun e => e.1 = c) < z c *
          Nat.card (MulAction.orbit (ConjAct G) (rep c)) := Nat.mul_lt_mul_of_pos_left hlt hzpos
      have : z c * Nat.card (MulAction.orbit (ConjAct G) (rep c)) ≤ Fintype.card G := by
        rw [← hG, mul_comm]
        exact Nat.mul_le_mul_left _ h2
      omega
    refine Set.eq_of_subset_of_ncard_le (hSorb c) ?_ (Set.toFinite _)
    rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    exact hle'
  have hmemS (c : Fin k) (g : G) (hg : IsConj g (rep c)) :
      ∃ i : Fin E.length, (E.get i).1 = c ∧ w i = g := by
    have : g ∈ (↑(S c) : Set G) := by rw [horb]; exact ConjAct.mem_orbit_conjAct.mpr hg
    simpa [S] using this
  -- the classes of the representatives are the conjugacy classes
  let f : Fin k → ConjClasses G := fun c => ConjClasses.mk (rep c)
  have hf : Function.Bijective f := by
    constructor
    · intro c c' hcc
      have hconj : IsConj (rep c) (rep c') := ConjClasses.mk_eq_mk_iff_isConj.mp hcc
      obtain ⟨i, hi, hwi⟩ := hmemS c (rep c) (IsConj.refl _)
      obtain ⟨j, hj, hwj⟩ := hmemS c' (rep c) hconj
      have := hinj (hwi.trans hwj.symm)
      rw [← hi, ← hj, this]
    · intro x
      obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
      obtain ⟨i, rfl⟩ := hbij.2 g
      exact ⟨(E.get i).1, ConjClasses.mk_eq_mk_iff_isConj.mpr (hwconj i)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

section Config

variable {n : ℕ} (C : Config) {φ : G →* Equiv.Perm (Fin n)} {gens : Fin C.r → G}

/-- Let `C` code the images under `φ : G → S_n` of generators of `G`, and let the chunk checks and
the final check of a cover of `G` by conjugates of the representatives `r_c` accept, with at most
`k + ∑ len` elements in `G`. If the centralizer of each `r_c` has at least `z_c` elements, with
`|G| ≤ z_c n_c` for the number `n_c` of listed elements of the class `c`, then `G` has `k`
conjugacy classes. -/
theorem Config.card_conjClasses (hb : n ≤ 2 ^ C.b) (hr : 0 < C.r)
    (hgc : ∀ a : Fin C.r, C.gc.getD a 0 = permCode C.b (φ (gens a)))
    (hgp : ∀ a : Fin C.r, C.gp.getD a [] = permVals (φ (gens a))⁻¹)
    (rep : Fin k → G) (roots : Fin k → ℕ) (hroot : ∀ c, roots c = permCode C.b (φ (rep c)))
    (chunks : List (Chunk k)) (total : ℕ)
    (hch : ∀ ch ∈ chunks, C.chunkOK roots ch = true) (hfin : C.finalOK roots chunks total = true)
    (hcard : Fintype.card G ≤ k + (chunks.map Chunk.len).sum) (z : Fin k → ℕ)
    (hz : ∀ c, z c ≤ Nat.card (MulAction.stabilizer (ConjAct G) (rep c)))
    (hzn : ∀ c, Fintype.card G ≤ z c * (1 + ((chunks.filter fun ch => ch.cls = c).map Chunk.len).sum)) :
    Nat.card (ConjClasses G) = k := by
  have hconj (a : ℕ) (g : G) : C.conj a (permCode C.b (φ g)) =
      permCode C.b (φ (gens ⟨a % C.r, Nat.mod_lt _ hr⟩ * g * (gens ⟨a % C.r, Nat.mod_lt _ hr⟩)⁻¹)) := by
    have h1 := hgc ⟨a % C.r, Nat.mod_lt _ hr⟩
    have h2 := hgp ⟨a % C.r, Nat.mod_lt _ hr⟩
    simp only at h1 h2
    rw [Config.conj, h1, h2, conjCode_permCode hb, map_mul, map_mul, map_inv]
  have hE : ∀ e ∈ C.entries roots chunks, ∃ g, IsConj (rep e.1) g ∧ permCode C.b (φ g) = e.2 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨c, rfl⟩ := List.mem_ofFn.mp he
      exact ⟨rep c, IsConj.refl _, (hroot c).symm⟩
    · obtain ⟨ch, hch', he⟩ := List.mem_flatMap.mp he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      let P : ℕ → Prop := fun x => ∃ g, IsConj (rep ch.cls) g ∧ permCode C.b (φ g) = x
      have hstep : ∀ a y, P y → P (C.conj a y) := by
        rintro a y ⟨g, hg, rfl⟩
        refine ⟨_, hg.trans (isConj_iff.mpr ⟨gens ⟨a % C.r, Nat.mod_lt _ hr⟩, rfl⟩), ?_⟩
        rw [hconj]
      have hroot' : P (roots ch.cls) := ⟨rep ch.cls, IsConj.refl _, (hroot _).symm⟩
      rcases C.run_mem hstep hroot' ch.len ch.prog _ [] (C.startStack_mem hstep hroot' ch.path) x hx
        with h | h
      · simp at h
      · exact h
  exact card_conjClasses_of_cover rep (fun g => permCode C.b (φ g)) (C.entries roots chunks) hE
    (C.nodup_entries roots chunks total hch hfin) (by rw [C.length_entries]; exact hcard) z hz
    (fun c => by rw [C.countP_entries]; exact hzn c)

omit [Fintype G] in
/-- Let the words `w_1, …, w_l` in the generators have products whose codes are pairwise distinct
and which commute with the product `r` of the word `w_r`. Then the centralizer of `r` has at least
`l` elements. -/
theorem Config.le_card_stabilizer_of_words [Finite G] (hb : n ≤ 2 ^ C.b)
    (hφ : Function.Injective φ) (hgc : ∀ a : Fin C.r, C.gc.getD a 0 = permCode C.b (φ (gens a)))
    (wr : List (Fin C.r)) (L : List (List (Fin C.r)))
    (hnd : strictlySorted (msort L.length 32 (L.map (C.wordCode n))) = true)
    (hcomm : L.all (fun wx => C.wordCode n (wx ++ wr) == C.wordCode n (wr ++ wx)) = true) :
    L.length ≤ Nat.card (MulAction.stabilizer (ConjAct G) (wr.map gens).prod) := by
  classical
  have hcode (w : List (Fin C.r)) : C.wordCode n w = permCode C.b (φ (w.map gens).prod) :=
    Config.wordCode_eq hb hgc w
  have hnodup : (L.map fun w => (w.map gens).prod).Nodup := by
    have h1 := ((msort_perm _ _ _).nodup_iff).mp (nodup_of_strictlySorted hnd)
    have h2 : L.map (C.wordCode n) = (L.map fun w => (w.map gens).prod).map
        (fun g => permCode C.b (φ g)) := by
      rw [List.map_map]
      exact List.map_congr_left fun w _ => hcode w
    rw [h2] at h1
    exact List.Nodup.of_map _ h1
  have hc : ∀ x ∈ L.map (fun w => (w.map gens).prod), x * (wr.map gens).prod = (wr.map gens).prod * x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    have h := List.all_eq_true.mp hcomm w hw
    rw [beq_iff_eq, hcode, hcode, List.map_append, List.map_append, List.prod_append,
      List.prod_append] at h
    exact hφ (permCode_injective hb h)
  simpa using le_card_stabilizer_of_list _ _ hnodup hc

end Config

end OpenTanuki.RepresentationTheory.ClassCover
