import Catalogue.PartitionAlgebras
import Catalogue.Properties.DiagramStacking
import Catalogue.Properties.Families.DiagramAlgebras

/-! The partition algebras `P_n(δ)` are associative and unital for every `n` (record O000260).

A partition diagram is stored as a restricted growth string `d`, whose blocks are the sets of points
with equal entries (`layer d`). The product of `P_n(δ)` places `d₁` above `d₂`, labels each of the
`3n` points by propagating the least label along the blocks for `3n` rounds, and renames the labels
of the outer points to a restricted growth string.

* The restricted growth strings of length `k` are exactly the strings that `rgsAux` lists, without
  repetition (`mem_rgsAux`, `nodup_rgsAux`); `normalize` returns a restricted growth string with the
  same equal entries (`normalize_spec`, `normalize_getD_eq_iff`), and a restricted growth string is
  determined by its equal entries (`rgs_unique`).
* After `f` rounds, the label of a point is the least point reachable in at most `f` links
  (`components_spec`), and every point connected to it is reachable in at most `3n` links
  (`conn_reach`), so the final label is the least point of its component (`lab_spec`).
* Hence the blocks of the stacked diagram are those of the stacking of the blocks of
  `Catalogue.Properties.DiagramStacking` (`layer_stack`), and the number of components removed from
  the middle row is its `κ` (`middleComponents_eq_kappa`). Associativity of stacking and the cocycle
  law of `κ` then give associativity (`isAssociative`), and the diagram with the blocks
  `{i, n + i}` is the identity (`isUnital`). -/

namespace Catalogue.Properties.PartitionAlgebraStacking

open PartitionAlgebras

/-- A restricted growth string continuing a string with `m` blocks: each entry is at most the
number of blocks so far, which it raises when it opens a new block. -/
def RGSFrom : ℕ → List ℕ → Prop
  | _, [] => True
  | m, v :: l => v ≤ m ∧ RGSFrom (max m (v + 1)) l

theorem mem_rgsAux {k m : ℕ} {l : List ℕ} : l ∈ rgsAux k m ↔ l.length = k ∧ RGSFrom m l := by
  induction k generalizing m l with
  | zero =>
    simp only [rgsAux, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, trivial⟩
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | succ k ih =>
    simp only [rgsAux, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨v, hv, t, ht, rfl⟩
      rw [ih] at ht
      exact ⟨by simp [ht.1], by omega, ht.2⟩
    · intro ⟨hl, hr⟩
      cases l with
      | nil => simp at hl
      | cons v t =>
        obtain ⟨hv, ht⟩ := hr
        exact ⟨v, by omega, t, ih.2 ⟨by simpa using hl, ht⟩, rfl⟩

theorem nodup_rgsAux (k m : ℕ) : (rgsAux k m).Nodup := by
  induction k generalizing m with
  | zero => simp [rgsAux]
  | succ k ih =>
    simp only [rgsAux]
    refine List.nodup_flatMap.2 ⟨fun v _ => (ih _).map (List.cons_injective), ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun v _ w _ hvw => ?_
    show List.Disjoint _ _
    rw [List.disjoint_left]
    intro l hv hw
    simp only [List.mem_map] at hv hw
    obtain ⟨t, -, rfl⟩ := hv
    obtain ⟨t', -, h⟩ := hw
    exact hvw (List.cons.inj h).1.symm

/-- The step of `normalize` that records the first occurrences. -/
def step (acc : List ℕ) (v : ℕ) : List ℕ := if v ∈ acc then acc else acc ++ [v]

theorem foldl_step_eq (acc l : List ℕ) :
    l.foldl (fun acc v => if v ∈ acc then acc else acc ++ [v]) acc = l.foldl step acc := rfl

/-- The list of first occurrences extends its start, contains every entry, and the indices of the
entries form a restricted growth string. -/
theorem foldl_step_spec (l acc : List ℕ) (hacc : acc.Nodup) :
    (∃ ext, l.foldl step acc = acc ++ ext) ∧ (l.foldl step acc).Nodup ∧
      (∀ v ∈ l, v ∈ l.foldl step acc) ∧
      RGSFrom acc.length (l.map fun v => (l.foldl step acc).idxOf v) := by
  induction l generalizing acc with
  | nil => exact ⟨⟨[], by simp⟩, by simpa using hacc, by simp, trivial⟩
  | cons v l ih =>
    have hs : (step acc v).Nodup := by
      unfold step; split_ifs with h
      · exact hacc
      · exact hacc.append (List.nodup_singleton v) (by simpa using h)
    obtain ⟨⟨ext, hext⟩, hnd, hmem, hrgs⟩ := ih (step acc v) hs
    have hv : v ∈ step acc v := by unfold step; split_ifs with h <;> simp [h]
    have hidx : (l.foldl step (step acc v)).idxOf v = (step acc v).idxOf v := by
      rw [hext, List.idxOf_append_of_mem hv]
    rw [List.foldl_cons, List.map_cons]
    refine ⟨?_, hnd, ?_, ?_⟩
    · by_cases h : v ∈ acc
      · have : step acc v = acc := by simp [step, h]
        rw [this] at hext ⊢; exact ⟨ext, hext⟩
      · have : step acc v = acc ++ [v] := by simp [step, h]
        rw [this] at hext ⊢; exact ⟨[v] ++ ext, by simpa using hext⟩
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · rw [hext]; exact List.mem_append_left _ hv
      · exact hmem w hw
    · refine ⟨?_, ?_⟩
      · rw [hidx]; unfold step; split_ifs with h
        · exact (List.idxOf_lt_length_of_mem h).le
        · rw [List.idxOf_append_of_notMem h]; simp
      · have hlen : max acc.length ((step acc v).idxOf v + 1) = (step acc v).length := by
          unfold step; split_ifs with h
          · have := List.idxOf_lt_length_of_mem h; omega
          · rw [List.idxOf_append_of_notMem h]; simp
        rw [hidx, hlen]; exact hrgs

/-- `normalize` returns a restricted growth string of the same length. -/
theorem normalize_spec (l : List ℕ) : RGSFrom 0 (normalize l) ∧ (normalize l).length = l.length := by
  have := (foldl_step_spec l [] List.nodup_nil).2.2.2
  exact ⟨this, by simp [PartitionAlgebras.normalize]⟩

/-- `normalize` preserves which entries are equal. -/
theorem normalize_getD_eq_iff (l : List ℕ) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) :
    (normalize l).getD i 0 = (normalize l).getD j 0 ↔ l.getD i 0 = l.getD j 0 := by
  have hmem := (foldl_step_spec l [] List.nodup_nil).2.2.1
  simp only [PartitionAlgebras.normalize, foldl_step_eq]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hj),
    List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  simp only [List.getElem_map]
  exact List.idxOf_inj (hmem _ (List.getElem_mem hi))

/-- Two restricted growth strings that continue the same blocks and agree on the old blocks are
equal when they have the same equal entries. -/
theorem rgs_unique {m : ℕ} {r r' : List ℕ} (hr : RGSFrom m r) (hr' : RGSFrom m r')
    (hlen : r.length = r'.length)
    (hker : ∀ i j, i < r.length → j < r.length → (r.getD i 0 = r.getD j 0 ↔ r'.getD i 0 = r'.getD j 0))
    (hold : ∀ i, i < r.length → (r.getD i 0 < m ∨ r'.getD i 0 < m) → r.getD i 0 = r'.getD i 0) :
    r = r' := by
  induction r generalizing m r' with
  | nil => exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | cons v t ih =>
    cases r' with
    | nil => simp at hlen
    | cons v' t' =>
      obtain ⟨hv, ht⟩ := hr
      obtain ⟨hv', ht'⟩ := hr'
      have hvv : v = v' := by
        have h0 := hold 0 (by simp)
        simp only [List.getD_cons_zero] at h0
        rcases Nat.lt_or_ge v m with h | h
        · exact h0 (Or.inl h)
        · rcases Nat.lt_or_ge v' m with h' | h'
          · exact h0 (Or.inr h')
          · omega
      subst hvv
      congr 1
      refine ih ht ht' (by simpa using hlen) (fun i j hi hj => ?_) (fun i hi hlt => ?_)
      · have := hker (i + 1) (j + 1) (by simp; omega) (by simp; omega)
        simpa using this
      · have hk := hker (i + 1) 0 (by simp; omega) (by simp)
        have hold' := hold (i + 1) (by simp; omega)
        simp only [List.getD_cons_succ, List.getD_cons_zero] at hk hold'
        rcases Nat.lt_or_ge (t.getD i 0) m with h | h
        · exact hold' (Or.inl h)
        rcases Nat.lt_or_ge (t'.getD i 0) m with h' | h'
        · exact hold' (Or.inr h')
        rcases hlt with hlt | hlt
        · have e1 : t.getD i 0 = v := by omega
          rw [e1, hk.1 e1]
        · have e2 : t'.getD i 0 = v := by omega
          rw [e2, hk.2 e2]

/-! ### The labels of the components -/

open DiagramStacking Relation

/-- The relation of a diagram given by a restricted growth string `d`: two points are linked when
they lie in the same block. -/
def layer (d : List ℕ) (x y : ℕ) : Prop := d.getD x 0 = d.getD y 0

variable (n : ℕ) (d₁ d₂ : List ℕ)

theorem linked_iff {p q : ℕ} (hp : p < 3 * n) (hq : q < 3 * n) :
    linked n d₁ d₂ p q = true ↔ link3 n (layer d₁) (layer d₂) p q := by
  simp only [linked, link3, DiagramStacking.Sym, layer, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inl ⟨h1, h2, Or.inl h3⟩
    · exact Or.inr ⟨h1, h2, hp, hq, Or.inl h3⟩
  · rintro (⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, -, -, h3 | h3⟩)
    · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inl ⟨⟨h1, h2⟩, h3.symm⟩
    · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inr ⟨⟨h1, h2⟩, h3.symm⟩

/-- Reachability in at most `f` links among the points `0, …, 3n - 1`. -/
def reach : ℕ → ℕ → ℕ → Prop
  | 0, p, q => p = q
  | f + 1, p, q => reach f p q ∨ ∃ r, r < 3 * n ∧ linked n d₁ d₂ p r = true ∧ reach f r q

variable {n d₁ d₂}

theorem reach_succ {f p q : ℕ} (h : reach n d₁ d₂ f p q) : reach n d₁ d₂ (f + 1) p q := Or.inl h

theorem reach_refl (f p : ℕ) : reach n d₁ d₂ f p p := by
  induction f with
  | zero => rfl
  | succ f ih => exact reach_succ ih

theorem reach_tail {f p u v : ℕ} (h : reach n d₁ d₂ f p u) (hv : v < 3 * n)
    (huv : linked n d₁ d₂ u v = true) : reach n d₁ d₂ (f + 1) p v := by
  induction f generalizing p with
  | zero =>
    have : p = u := h
    subst this
    exact Or.inr ⟨v, hv, huv, rfl⟩
  | succ f ih =>
    rcases h with h | ⟨r, hr, hpr, h⟩
    · exact reach_succ (ih h)
    · exact Or.inr ⟨r, hr, hpr, ih h⟩

theorem reach_conn {f p q : ℕ} (hp : p < 3 * n) (h : reach n d₁ d₂ f p q) :
    conn3 n (layer d₁) (layer d₂) p q := by
  induction f generalizing p with
  | zero =>
    have : p = q := h
    subst this; exact .refl
  | succ f ih =>
    rcases h with h | ⟨r, hr, hpr, h⟩
    · exact ih hp h
    · exact ReflTransGen.head ((linked_iff n d₁ d₂ hp hr).1 hpr) (ih hr h)

/-- The fold that takes minima. -/
theorem foldl_min_spec (g : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (fun m q => min m (g q)) a ≤ a ∧ (∀ q ∈ l, l.foldl (fun m q => min m (g q)) a ≤ g q) ∧
      (l.foldl (fun m q => min m (g q)) a = a ∨ ∃ q ∈ l, l.foldl (fun m q => min m (g q)) a = g q) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    obtain ⟨h1, h2, h3⟩ := ih (min a (g x))
    refine ⟨h1.trans (min_le_left _ _), ⟨h1.trans (min_le_right _ _), h2⟩, ?_⟩
    rcases h3 with h | h
    · rcases min_choice a (g x) with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr h)

theorem getD_map_range (g : ℕ → ℕ) {k p : ℕ} (hp : p < k) : ((List.range k).map g).getD p 0 = g p := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp)]; simp

/-- After `f` rounds, the label of a point `p < 3n` is the least point reachable from `p` in at most
`f` links. -/
theorem components_spec (f : ℕ) {p : ℕ} (hp : p < 3 * n) :
    IsLeast {r | r < 3 * n ∧ reach n d₁ d₂ f p r} ((components n d₁ d₂ f).getD p 0) := by
  induction f generalizing p with
  | zero =>
    have : (components n d₁ d₂ 0).getD p 0 = p := by
      simp only [components]; rw [List.getD_eq_getElem _ _ (by simpa using hp)]; simp
    rw [this]
    exact ⟨⟨hp, rfl⟩, fun r hr => le_of_eq hr.2⟩
  | succ f ih =>
    have e : (components n d₁ d₂ (f + 1)).getD p 0 =
        ((List.range (3 * n)).filter fun q => linked n d₁ d₂ p q).foldl
          (fun m q => min m ((components n d₁ d₂ f).getD q 0)) ((components n d₁ d₂ f).getD p 0) := by
      simp only [components]
      exact getD_map_range _ hp
    rw [e]
    obtain ⟨h1, h2, h3⟩ := foldl_min_spec (fun q => (components n d₁ d₂ f).getD q 0)
      ((List.range (3 * n)).filter fun q => linked n d₁ d₂ p q) ((components n d₁ d₂ f).getD p 0)
    refine ⟨?_, fun s hs => ?_⟩
    · rcases h3 with h | ⟨q, hq, h⟩
      · rw [h]; exact ⟨(ih hp).1.1, reach_succ (ih hp).1.2⟩
      · rw [List.mem_filter, List.mem_range] at hq
        rw [h]
        exact ⟨(ih hq.1).1.1, Or.inr ⟨q, hq.1, hq.2, (ih hq.1).1.2⟩⟩
    · obtain ⟨hs3, hs⟩ := hs
      rcases hs with hs | ⟨q, hq, hpq, hs⟩
      · exact h1.trans ((ih hp).2 ⟨hs3, hs⟩)
      · exact (h2 q (by rw [List.mem_filter, List.mem_range]; exact ⟨hq, hpq⟩)).trans
          ((ih hq).2 ⟨hs3, hs⟩)

/-- A chain from a point of a set to a point outside it has a link leaving the set. -/
theorem exists_exit {r : ℕ → ℕ → Prop} {S : ℕ → Prop} {p q : ℕ} (h : ReflTransGen r p q) (hp : S p)
    (hq : ¬ S q) : ∃ u v, S u ∧ ¬ S v ∧ r u v := by
  induction h with
  | refl => exact absurd hp hq
  | @tail b c _ hbc ih =>
    by_cases hb : S b
    · exact ⟨b, c, hb, hq, hbc⟩
    · exact ih hb

open Classical in
/-- Every point connected to `p` is reachable from `p` in at most `3n` links: until the points
reachable in at most `f` links include all points connected to `p`, there are at least `f + 1` of
them. -/
theorem conn_reach {p q : ℕ} (hp : p < 3 * n) (hq : q < 3 * n)
    (h : conn3 n (layer d₁) (layer d₂) p q) : reach n d₁ d₂ (3 * n) p q := by
  let B : ℕ → Finset ℕ := fun f => (Finset.range (3 * n)).filter (reach n d₁ d₂ f p)
  have hB : ∀ f, B f ⊆ B (f + 1) := fun f r hr => by
    simp only [B, Finset.mem_filter] at hr ⊢; exact ⟨hr.1, reach_succ hr.2⟩
  have G : ∀ f, (∀ r, r < 3 * n → conn3 n (layer d₁) (layer d₂) p r → reach n d₁ d₂ f p r) ∨
      f + 1 ≤ (B f).card := by
    intro f
    induction f with
    | zero =>
      right
      have : p ∈ B 0 := by simp only [B, Finset.mem_filter, Finset.mem_range]; exact ⟨hp, rfl⟩
      exact Finset.card_pos.2 ⟨p, this⟩
    | succ f ih =>
      by_cases hall : ∀ r, r < 3 * n → conn3 n (layer d₁) (layer d₂) p r → reach n d₁ d₂ f p r
      · exact Or.inl fun r hr hc => reach_succ (hall r hr hc)
      · rcases ih with ih | ih
        · exact absurd ih hall
        right
        obtain ⟨r, hr, hc, hnr⟩ : ∃ r, r < 3 * n ∧ conn3 n (layer d₁) (layer d₂) p r ∧
            ¬ reach n d₁ d₂ f p r := by
          by_contra hcon
          exact hall fun r hr hc => by by_contra h'; exact hcon ⟨r, hr, hc, h'⟩
        obtain ⟨u, v, hu, hv, huv⟩ := exists_exit (S := reach n d₁ d₂ f p) hc (reach_refl f p) hnr
        have hlt := link3_lt huv
        have hv' : reach n d₁ d₂ (f + 1) p v :=
          reach_tail hu hlt.2 ((linked_iff n d₁ d₂ hlt.1 hlt.2).2 huv)
        have hss : B f ⊂ B (f + 1) := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨hB f, fun heq => hv ?_⟩
          have : v ∈ B (f + 1) := by
            simp only [B, Finset.mem_filter, Finset.mem_range]; exact ⟨hlt.2, hv'⟩
          rw [← heq] at this
          simp only [B, Finset.mem_filter] at this
          exact this.2
        have := Finset.card_lt_card hss
        omega
  rcases G (3 * n) with h' | h'
  · exact h' q hq h
  · have : (B (3 * n)).card ≤ 3 * n := by
      simpa using Finset.card_filter_le (Finset.range (3 * n)) (reach n d₁ d₂ (3 * n) p)
    omega

/-- The label of a point `p < 3n` after `3n` rounds is the least point connected to `p`. -/
theorem lab_spec {p : ℕ} (hp : p < 3 * n) :
    IsLeast {r | r < 3 * n ∧ conn3 n (layer d₁) (layer d₂) p r}
      ((components n d₁ d₂ (3 * n)).getD p 0) := by
  have h := components_spec (d₁ := d₁) (d₂ := d₂) (3 * n) hp
  have e : {r | r < 3 * n ∧ reach n d₁ d₂ (3 * n) p r} =
      {r | r < 3 * n ∧ conn3 n (layer d₁) (layer d₂) p r} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, reach_conn hp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, conn_reach hp h1 h2⟩⟩
  rwa [e] at h

/-- Two points have the same label exactly when they are connected. -/
theorem lab_eq_iff {p q : ℕ} (hp : p < 3 * n) (hq : q < 3 * n) :
    (components n d₁ d₂ (3 * n)).getD p 0 = (components n d₁ d₂ (3 * n)).getD q 0 ↔
      conn3 n (layer d₁) (layer d₂) p q := by
  constructor
  · intro h
    have h1 := (lab_spec (d₁ := d₁) (d₂ := d₂) hp).1.2
    have h2 := (lab_spec (d₁ := d₁) (d₂ := d₂) hq).1.2
    rw [h] at h1
    exact h1.trans (conn3_symm h2)
  · intro h
    have e : {r | r < 3 * n ∧ conn3 n (layer d₁) (layer d₂) p r} =
        {r | r < 3 * n ∧ conn3 n (layer d₁) (layer d₂) q r} := by
      ext r
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (conn3_symm h).trans h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h.trans h2⟩⟩
    have := lab_spec (d₁ := d₁) (d₂ := d₂) hp
    rw [e] at this
    exact this.unique (lab_spec hq)

theorem length_components (f : ℕ) : (components n d₁ d₂ f).length = 3 * n := by
  cases f <;> simp [components]

theorem length_outerLabels : (outerLabels n d₁ d₂).length = 2 * n := by
  simp [outerLabels]; omega

/-- The labels of the outer points of the stacked picture. -/
theorem outerLabels_getD {x : ℕ} (hx : x < 2 * n) :
    (outerLabels n d₁ d₂).getD x 0 = (components n d₁ d₂ (3 * n)).getD (outer n x) 0 := by
  simp only [outerLabels]
  by_cases h : x < n
  · rw [List.getD_append _ _ _ _ (by simpa using h), getD_map_range _ h]
    simp [outer, h]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.length_range,
      getD_map_range _ (by omega)]
    simp only [outer, h, ite_false]
    congr 1; omega

/-- The stacked diagram links two points `x, y < 2n` exactly when the stacking links them. -/
theorem stack_getD_eq_iff {x y : ℕ} (hx : x < 2 * n) (hy : y < 2 * n) :
    (stack n d₁ d₂).getD x 0 = (stack n d₁ d₂).getD y 0 ↔ comp n (layer d₁) (layer d₂) x y := by
  unfold stack
  rw [normalize_getD_eq_iff _ (by rwa [length_outerLabels]) (by rwa [length_outerLabels]),
    outerLabels_getD hx, outerLabels_getD hy]
  exact lab_eq_iff (outer_lt hx) (outer_lt hy)

/-- The stacked diagram is a partition diagram. -/
theorem stack_mem : stack n d₁ d₂ ∈ diagrams n := by
  unfold diagrams
  rw [mem_rgsAux]
  have := normalize_spec (outerLabels n d₁ d₂)
  exact ⟨by rw [stack, this.2, length_outerLabels], this.1⟩

theorem mem_outerLabels {p : ℕ} :
    p ∈ outerLabels n d₁ d₂ ↔ ∃ x, x < 2 * n ∧ (components n d₁ d₂ (3 * n)).getD (outer n x) 0 = p := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [length_outerLabels] at hx
    exact ⟨x, hx, by rw [← outerLabels_getD hx, List.getD_eq_getElem]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, by rwa [length_outerLabels], by rw [← outerLabels_getD hx, List.getD_eq_getElem]⟩

/-- A middle point is counted by `middleComponents` exactly when it is the least point of a
component that lies in the middle row. -/
theorem mid_iff {p : ℕ} (hp1 : n ≤ p) (hp2 : p < 2 * n) :
    ((components n d₁ d₂ (3 * n)).getD p 0 = p ∧ p ∉ outerLabels n d₁ d₂) ↔
      p ∈ minSet (conn3 n (layer d₁) (layer d₂))
        (window (conn3 n (layer d₁) (layer d₂)) n (2 * n) n (2 * n)) := by
  have hp3 : p < 3 * n := by omega
  rw [mem_minSet, mem_window, mem_outerLabels]
  constructor
  · rintro ⟨hl, hno⟩
    have hcls : ∀ q, conn3 n (layer d₁) (layer d₂) p q → n ≤ q ∧ q < 2 * n := by
      intro q hq
      rcases conn3_lt hq with rfl | ⟨-, hq3⟩
      · exact ⟨hp1, hp2⟩
      by_contra hcon
      apply hno
      refine ⟨if q < n then q else q - n, by split_ifs <;> omega, ?_⟩
      have ho : outer n (if q < n then q else q - n) = q := by
        simp only [outer]; split_ifs <;> omega
      rw [ho, ← hl]
      exact ((lab_eq_iff hp3 hq3).2 hq).symm
    refine ⟨⟨⟨hp1, hp2⟩, hcls⟩, fun q _ hq => ?_⟩
    rw [← hl]
    exact (lab_spec hp3).2 ⟨(by have := hcls q hq; omega), hq⟩
  · rintro ⟨⟨-, hcls⟩, hmin⟩
    have hl := lab_spec (d₁ := d₁) (d₂ := d₂) hp3
    have hlp : (components n d₁ d₂ (3 * n)).getD p 0 = p := by
      refine le_antisymm (hl.2 ⟨hp3, .refl⟩) (hmin _ (mem_window.2 ⟨hcls _ hl.1.2, fun q hq =>
        hcls q (hl.1.2.trans hq)⟩) hl.1.2)
    refine ⟨hlp, fun ⟨x, hx, hxp⟩ => ?_⟩
    have hox := outer_lt (n := n) hx
    have h1 := (lab_spec (d₁ := d₁) (d₂ := d₂) hox).1.2
    rw [hxp] at h1
    have := hcls _ (conn3_symm h1)
    simp only [outer] at this; split_ifs at this <;> omega

/-- The number of components removed from the middle row is `κ` of the two partitions. -/
theorem middleComponents_eq_kappa :
    middleComponents n d₁ d₂ = kappa n (layer d₁) (layer d₂) := by
  unfold middleComponents kappa numMin
  rw [length_filter_range]
  have himg : ((Finset.range n).filter fun j =>
      ((components n d₁ d₂ (3 * n)).getD (n + j) 0 == n + j &&
        !(outerLabels n d₁ d₂).contains (n + j)) = true).image (n + ·) =
      minSet (conn3 n (layer d₁) (layer d₂))
        (window (conn3 n (layer d₁) (layer d₂)) n (2 * n) n (2 * n)) := by
    ext p
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hj
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        List.contains_iff_mem] at hj
      exact (mid_iff (by omega) (by omega)).1 hj.2
    · intro hp
      have hpw := (mem_window.1 (mem_minSet.1 hp).1).1
      refine ⟨p - n, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      have e : n + (p - n) = p := by omega
      simp only [e, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        List.contains_iff_mem]
      exact ⟨by omega, (mid_iff hpw.1 hpw.2).2 hp⟩
  rw [← himg, Finset.card_image_of_injective _ (add_right_injective n)]

/-! ### Associativity and the identity -/

theorem layer_isEquivOn (d : List ℕ) : IsEquivOn (n := n) (layer d) :=
  ⟨fun _ _ => rfl, fun _ _ h => h.symm, fun _ _ _ h h' => h.trans h'⟩

/-- Two partition diagrams with the same blocks are equal. -/
theorem eq_of_layer_iff {r r' : List ℕ} (hr : r ∈ diagrams n) (hr' : r' ∈ diagrams n)
    (h : ∀ x y, x < 2 * n → y < 2 * n → (layer r x y ↔ layer r' x y)) : r = r' := by
  unfold diagrams at hr hr'
  rw [mem_rgsAux] at hr hr'
  exact rgs_unique hr.2 hr'.2 (hr.1.trans hr'.1.symm) (fun i j hi hj => h i j (hr.1 ▸ hi)
    (hr.1 ▸ hj)) (fun i _ h => by omega)

/-- The blocks of the stacked diagram are those of the stacking of the blocks. -/
theorem layer_stack {x y : ℕ} (hx : x < 2 * n) (hy : y < 2 * n) :
    layer (stack n d₁ d₂) x y ↔ comp n (layer d₁) (layer d₂) x y :=
  stack_getD_eq_iff hx hy

/-- Stacking partition diagrams is associative. -/
theorem stack_assoc (A B C : List ℕ) : stack n (stack n A B) C = stack n A (stack n B C) := by
  refine eq_of_layer_iff stack_mem stack_mem fun x y hx hy => ?_
  rw [layer_stack hx hy, layer_stack hx hy,
    comp_congr (L₁' := comp n (layer A) (layer B)) (L₂' := layer C)
      (fun _ _ hx hy => layer_stack hx hy) (fun _ _ _ _ => Iff.rfl),
    comp_congr (L₁' := layer A) (L₂' := comp n (layer B) (layer C))
      (fun _ _ _ _ => Iff.rfl) (fun _ _ hx hy => layer_stack hx hy)]
  exact comp_assoc _ _ _ hx hy

/-- The numbers of components removed from the middle row satisfy the cocycle law. -/
theorem middleComponents_cocycle (A B C : List ℕ) :
    middleComponents n A B + middleComponents n (stack n A B) C =
      middleComponents n B C + middleComponents n A (stack n B C) := by
  simp only [middleComponents_eq_kappa]
  rw [kappa_congr (L₁' := comp n (layer A) (layer B)) (L₂' := layer C)
      (fun _ _ hx hy => layer_stack hx hy) (fun _ _ _ _ => Iff.rfl),
    kappa_congr (L₁' := layer A) (L₂' := comp n (layer B) (layer C))
      (fun _ _ _ _ => Iff.rfl) (fun _ _ hx hy => layer_stack hx hy)]
  exact kappa_cocycle _ _ _

variable (n) in
/-- The identity partition diagram, with the blocks `{i, n + i}`: its restricted growth string is
`0, 1, …, n - 1, 0, 1, …, n - 1`. -/
def identity : List ℕ := List.range n ++ List.range n

theorem rgsFrom_of_lt {M : ℕ} {l : List ℕ} (h : ∀ v ∈ l, v < M) : RGSFrom M l := by
  induction l with
  | nil => trivial
  | cons v l ih =>
    refine ⟨(h v (by simp)).le, ?_⟩
    rw [max_eq_left (h v (by simp))]
    exact ih fun w hw => h w (by simp [hw])

theorem rgsFrom_range'_append (m k : ℕ) (l : List ℕ) (h : RGSFrom (m + k) l) :
    RGSFrom m (List.range' m k ++ l) := by
  induction k generalizing m with
  | zero => simpa using h
  | succ k ih =>
    rw [List.range'_succ, List.cons_append]
    refine ⟨le_rfl, ?_⟩
    rw [max_eq_right (by omega)]
    exact ih (m + 1) (by rwa [Nat.add_right_comm, Nat.add_assoc])

theorem identity_mem : identity n ∈ diagrams n := by
  unfold diagrams identity
  rw [mem_rgsAux]
  refine ⟨by simp; omega, ?_⟩
  rw [List.range_eq_range']
  exact rgsFrom_range'_append 0 n _ (rgsFrom_of_lt fun v hv => by simpa using hv)

theorem identity_getD {p : ℕ} (hp : p < 2 * n) :
    (identity n).getD p 0 = if p < n then p else p - n := by
  unfold identity
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_range,
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp

theorem identity_isIdentity : IsIdentity (n := n) (layer (identity n)) := by
  intro p q hp hq
  simp only [DiagramStacking.Sym, layer, identity_getD hp, identity_getD hq]
  constructor
  · rintro (h | h) <;> split_ifs at h <;> omega
  · rintro (h | h | h) <;> split_ifs <;> omega

theorem stack_identity_left {A : List ℕ} (hA : A ∈ diagrams n) : stack n (identity n) A = A :=
  eq_of_layer_iff stack_mem hA fun x y hx hy => by
    rw [layer_stack hx hy]
    exact comp_id_left identity_isIdentity (layer_isEquivOn A) hx hy

theorem stack_identity_right {A : List ℕ} (hA : A ∈ diagrams n) : stack n A (identity n) = A :=
  eq_of_layer_iff stack_mem hA fun x y hx hy => by
    rw [layer_stack hx hy]
    exact comp_id_right identity_isIdentity (layer_isEquivOn A) hx hy

theorem middleComponents_identity_left (A : List ℕ) : middleComponents n (identity n) A = 0 := by
  rw [middleComponents_eq_kappa]; exact kappa_id_left identity_isIdentity

theorem middleComponents_identity_right (A : List ℕ) : middleComponents n A (identity n) = 0 := by
  rw [middleComponents_eq_kappa]; exact kappa_id_right identity_isIdentity

theorem diagram_idxOf {d : List ℕ} (hd : d ∈ diagrams n) : diagram n ((diagrams n).idxOf d) = d := by
  unfold diagram
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hd), List.getElem_idxOf]

theorem diagram_mem {a : ℕ} (ha : a < (diagrams n).length) : diagram n a ∈ diagrams n := by
  unfold diagram; rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha

theorem idxOf_diagram {a : ℕ} (ha : a < (diagrams n).length) : (diagrams n).idxOf (diagram n a) = a := by
  unfold diagram; rw [List.getD_eq_getElem _ _ ha]
  exact (nodup_rgsAux _ _).idxOf_getElem a ha

theorem diagram_inj {a b : ℕ} (ha : a < (diagrams n).length) (hb : b < (diagrams n).length)
    (h : diagram n a = diagram n b) : a = b := by
  rw [← idxOf_diagram ha, ← idxOf_diagram hb, h]

open DiagramAlgebras

/-- The partition algebra `P_n(δ)` is associative for every `n`, every field `F`, and every
`δ ∈ F`: stacking partition diagrams is associative, and the numbers of components removed from the
middle row satisfy `κ(d₁, d₂) + κ(d₁ ∘ d₂, d₃) = κ(d₂, d₃) + κ(d₁, d₂ ∘ d₃)`. -/
theorem isAssociative (n : ℕ) (F : Type*) [Field F] (δ : F) :
    IsAssociative (PartitionAlgebras n F δ) := by
  refine isAssociative_of_diagramTable δ (diagram n) (stack n) (middleComponents n)
    (fun a b => (diagrams n).idxOf (stack n (diagram n a) (diagram n b)))
    (fun a b => middleComponents n (diagram n a) (diagram n b)) (fun a b c => rfl)
    (fun a _ b _ => ⟨(diagram_idxOf stack_mem).symm, rfl, List.idxOf_lt_length_of_mem stack_mem⟩)
    (fun a ha b hb h => diagram_inj ha hb h) (fun a _ b _ c _ => ?_)
  simp only [diagram_idxOf stack_mem]
  exact ⟨by rw [stack_assoc], middleComponents_cocycle _ _ _⟩

/-- The partition algebra `P_n(δ)` is unital for every `n`, every field `F`, and every `δ ∈ F`: the
diagram with the blocks `{i, n + i}` is the identity. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] (δ : F) :
    Properties.IsUnital (PartitionAlgebras n F δ) := by
  refine isUnital_of_diagramTable δ (diagram n) (stack n) (middleComponents n)
    (fun a b => (diagrams n).idxOf (stack n (diagram n a) (diagram n b)))
    (fun a b => middleComponents n (diagram n a) (diagram n b)) (fun a b c => rfl)
    (fun a _ b _ => ⟨(diagram_idxOf stack_mem).symm, rfl, List.idxOf_lt_length_of_mem stack_mem⟩)
    (fun a ha b hb h => diagram_inj ha hb h) ((diagrams n).idxOf (identity n))
    (List.idxOf_lt_length_of_mem identity_mem) (fun a ha => ?_)
  rw [diagram_idxOf identity_mem, stack_identity_left (diagram_mem ha),
    stack_identity_right (diagram_mem ha), idxOf_diagram ha]
  exact ⟨rfl, rfl, middleComponents_identity_left _, middleComponents_identity_right _⟩

end Catalogue.Properties.PartitionAlgebraStacking
