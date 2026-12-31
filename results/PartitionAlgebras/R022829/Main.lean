import Catalogue.PartitionAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Bilinear.NaiveBounds
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Field
import OpenTanuki.Catalogue.SelectionFlattening

/-! The diagrams on `n` strands are the restricted growth strings of length `2n`, and their number
is the Stirling double sum for `B(2n)`. Placing any diagram `d` above the identity diagram joins
each middle point `j'` only to the bottom point below it, so after two rounds of propagation every
point carries the least point of its block of `d`, the outer points induce `d` again, and no
component is left in the middle row: `d · 1 = d` with no factor `δ`. The third flattening therefore
contains an identity matrix of size `B(2n)`. -/

namespace PartitionAlgebras.R022829
open OpenTanuki Catalogue Finset Module

/-- The number of restricted growth strings of length `k` that continue a string with `m`
blocks. -/
def L (k m : ℕ) : ℕ := (PartitionAlgebras.rgsAux k m).length

theorem L_zero (m : ℕ) : L 0 m = 1 := rfl

/-- The first entry is one of the `m` old blocks or the new block `m`. -/
theorem L_succ (k m : ℕ) : L (k + 1) m = m * L k m + L k (m + 1) := by
  unfold L
  rw [PartitionAlgebras.rgsAux, List.length_flatMap, List.range_succ, List.map_append,
    List.sum_append]
  simp only [List.length_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [max_eq_right (Nat.le_succ m)]
  congr 1
  have h1 : (List.range m).map (fun v => (PartitionAlgebras.rgsAux k (max m (v + 1))).length) =
      (List.range m).map (fun _ => (PartitionAlgebras.rgsAux k m).length) :=
    List.map_congr_left (fun v hv => by rw [max_eq_left (List.mem_range.mp hv)])
  rw [h1, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]

/-- The `t`-th forward difference of `x ↦ x^k` at `m`:
`∑_{j ≤ t} (-1)^(t-j) binom(t, j) (m + j)^k`. -/
def D (t k m : ℕ) : ℚ :=
  ∑ j ∈ range (t + 1), (-1 : ℚ) ^ (t - j) * (t.choose j : ℚ) * ((m : ℚ) + j) ^ k

/-- The same sum with an extra factor `j`. -/
def E (t k m : ℕ) : ℚ :=
  ∑ j ∈ range (t + 1), (-1 : ℚ) ^ (t - j) * (t.choose j : ℚ) * (j : ℚ) * ((m : ℚ) + j) ^ k

/-- `∑_{t ≤ T} Δ^t[x^k](m) / t!`. -/
def Φ (T k m : ℕ) : ℚ := ∑ t ∈ range (T + 1), D t k m / (t.factorial : ℚ)

/-- The `t`-th forward difference of a polynomial of degree `k < t` vanishes. -/
theorem D_eq_zero {t k : ℕ} (h : k < t) (m : ℕ) : D t k m = 0 := by
  have h1 := fwdDiff_iter_eq_sum_shift (1 : ℚ) (fun r : ℚ => r ^ k) t (m : ℚ)
  rw [fwdDiff_iter_pow_eq_zero_of_lt h, Pi.zero_apply, eq_comm] at h1
  unfold D
  rw [← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [zsmul_eq_mul, nsmul_eq_mul]

theorem D_succ_pow (t k m : ℕ) : D t (k + 1) m = m * D t k m + E t k m := by
  unfold D E
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem E_zero (k m : ℕ) : E 0 k m = 0 := by
  simp [E]

theorem E_succ (t k m : ℕ) : E (t + 1) k m = ((t : ℚ) + 1) * D t k (m + 1) := by
  unfold E D
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : ((t + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) = ((t : ℚ) + 1) * (t.choose j : ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq t j).symm
  rw [show t + 1 - (j + 1) = t - j by omega]
  push_cast
  linear_combination ((-1 : ℚ) ^ (t - j) * ((m : ℚ) + (j + 1)) ^ k) * hc

theorem Φ_succ (T k m : ℕ) : Φ (T + 1) (k + 1) m = m * Φ (T + 1) k m + Φ T k (m + 1) := by
  unfold Φ
  simp only [D_succ_pow, add_div, Finset.sum_add_distrib, Finset.mul_sum, mul_div_assoc]
  congr 1
  rw [Finset.sum_range_succ', E_zero, zero_div, add_zero]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [E_succ, Nat.factorial_succ, Nat.cast_mul]
  have h1 : (t.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((t + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at h2 ⊢
  field_simp

theorem Φ_raise {T k : ℕ} (h : k ≤ T) (m : ℕ) : Φ (T + 1) k m = Φ T k m := by
  unfold Φ
  rw [Finset.sum_range_succ, D_eq_zero (by omega), zero_div, add_zero]

theorem L_eq : ∀ k m, (L k m : ℚ) = Φ k k m
  | 0, m => by simp [L_zero, Φ, D]
  | k + 1, m => by
    rw [L_succ, Nat.cast_add, Nat.cast_mul, L_eq k m, L_eq k (m + 1), Φ_succ, Φ_raise (le_refl k)]

/-- The number of partition diagrams on `n` strands is the Stirling double sum for `B(2n)`. -/
theorem card_diagrams (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 (2 * n), (∑ j ∈ Finset.Icc 0 k, ((((-(1 : ℚ)) ^ (k - j)) *
      ((j : ℚ) ^ (2 * n))) / (((Nat.factorial j : ℕ) : ℚ) * ((Nat.factorial (k - j) : ℕ) : ℚ))))) =
      ((PartitionAlgebras.diagrams n).length : ℚ) := by
  change _ = (L (2 * n) 0 : ℚ)
  rw [L_eq, Φ, ← Nat.range_succ_eq_Icc_zero]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [D, Finset.sum_div, ← Nat.range_succ_eq_Icc_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.cast_choose ℚ hjt]
  have h1 : (j.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((t - j).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (t.factorial : ℚ) ≠ 0 := by positivity
  simp only [Nat.cast_zero, zero_add]
  field_simp




/-- The restricted growth property: each entry is at most the number of blocks before it. -/
def RG : List ℕ → ℕ → Prop
  | [], _ => True
  | v :: l, m => v ≤ m ∧ RG l (max m (v + 1))

theorem mem_rgsAux_iff : ∀ (k m : ℕ) (l : List ℕ),
    l ∈ PartitionAlgebras.rgsAux k m ↔ l.length = k ∧ RG l m
  | 0, m, l => by cases l <;> simp [PartitionAlgebras.rgsAux, RG]
  | k + 1, m, l => by
    cases l with
    | nil => simp [PartitionAlgebras.rgsAux]
    | cons v l =>
      simp only [PartitionAlgebras.rgsAux, List.mem_flatMap, List.mem_range, List.mem_map,
        List.length_cons, RG]
      constructor
      · rintro ⟨w, hw, l', hl', he⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        have := (mem_rgsAux_iff k _ l').mp hl'
        exact ⟨by omega, by omega, this.2⟩
      · rintro ⟨hlen, hv, hr⟩
        exact ⟨v, by omega, l, (mem_rgsAux_iff k _ l).mpr ⟨by omega, hr⟩, rfl⟩

theorem nodup_rgsAux : ∀ k m, (PartitionAlgebras.rgsAux k m).Nodup
  | 0, m => by simp [PartitionAlgebras.rgsAux]
  | k + 1, m => by
    rw [PartitionAlgebras.rgsAux, List.nodup_flatMap]
    refine ⟨fun v _ => (nodup_rgsAux k _).map (fun a b h => (List.cons.inj h).2), ?_⟩
    refine List.nodup_range.imp_of_mem fun {v w} _ _ hvw => ?_
    intro x hx hy
    obtain ⟨l1, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨l2, -, h⟩ := List.mem_map.mp hy
    exact hvw (List.cons.inj h).1.symm

/-- The step of `normalize` that collects the first occurrences. -/
theorem RG_foldl : ∀ (l : List ℕ) (m : ℕ), RG l m → ∃ M, m ≤ M ∧
    l.foldl (fun acc v => if v ∈ acc then acc else acc ++ [v]) (List.range m) = List.range M ∧
    ∀ v ∈ l, v < M
  | [], m, _ => ⟨m, le_rfl, rfl, by simp⟩
  | v :: l, m, ⟨hv, hl⟩ => by
    have hstep : (if v ∈ List.range m then List.range m else List.range m ++ [v]) =
        List.range (max m (v + 1)) := by
      by_cases h : v < m
      · rw [ite_eq_left (List.mem_range.mpr h), max_eq_left (by omega)]
      · have hvm : v = m := by omega
        subst hvm
        rw [ite_eq_right (by simp), max_eq_right (by omega), List.range_succ]
    obtain ⟨M, hM, hf, hlt⟩ := RG_foldl l _ hl
    refine ⟨M, le_trans (le_max_left _ _) hM, ?_, ?_⟩
    · rw [List.foldl_cons, hstep, hf]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact lt_of_lt_of_le (by omega) hM
      · exact hlt w hw

theorem idxOf_range {M v : ℕ} (h : v < M) : (List.range M).idxOf v = v := by
  have hmem : v ∈ List.range M := List.mem_range.mpr h
  have hlt := List.idxOf_lt_length_of_mem hmem
  have hg := List.getElem_idxOf hlt
  rw [List.getElem_range] at hg
  exact hg

theorem normalize_RG (l : List ℕ) (h : RG l 0) : PartitionAlgebras.normalize l = l := by
  obtain ⟨M, -, hf, hv⟩ := RG_foldl l 0 h
  simp only [List.range_zero] at hf
  unfold PartitionAlgebras.normalize
  simp only [hf]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun v hv' => idxOf_range (hv v hv')

theorem foldl_map_inj (f : ℕ → ℕ) (S : Set ℕ) (hf : Set.InjOn f S) :
    ∀ (l acc : List ℕ), (∀ v ∈ acc, v ∈ S) → (∀ v ∈ l, v ∈ S) →
      (l.map f).foldl (fun acc v => if v ∈ acc then acc else acc ++ [v]) (acc.map f) =
        (l.foldl (fun acc v => if v ∈ acc then acc else acc ++ [v]) acc).map f
  | [], acc, _, _ => rfl
  | v :: l, acc, hacc, hl => by
    simp only [List.map_cons, List.foldl_cons]
    have hvS : v ∈ S := hl v (List.mem_cons_self ..)
    have hmem : f v ∈ acc.map f ↔ v ∈ acc := by
      constructor
      · intro h
        obtain ⟨w, hw, he⟩ := List.mem_map.mp h
        rw [hf (hacc w hw) hvS he] at hw
        exact hw
      · intro h
        exact List.mem_map_of_mem h
    have e : (if f v ∈ acc.map f then acc.map f else acc.map f ++ [f v]) =
        (if v ∈ acc then acc else acc ++ [v]).map f := by
      by_cases h : v ∈ acc
      · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hmem.mp h')), ite_eq_right h, List.map_append]
        rfl
    rw [e]
    apply foldl_map_inj f S hf l
    · intro w hw
      split_ifs at hw with h
      · exact hacc w hw
      · rcases List.mem_append.mp hw with hw | hw
        · exact hacc w hw
        · rw [List.mem_singleton.mp hw]; exact hvS
    · intro w hw
      exact hl w (List.mem_cons_of_mem _ hw)

theorem idxOf_map_inj (f : ℕ → ℕ) (S : Set ℕ) (hf : Set.InjOn f S) :
    ∀ (l : List ℕ) (v : ℕ), (∀ w ∈ l, w ∈ S) → v ∈ S → (l.map f).idxOf (f v) = l.idxOf v
  | [], v, _, _ => rfl
  | a :: l, v, hl, hv => by
    simp only [List.map_cons, List.idxOf_cons]
    have haS : a ∈ S := hl a (List.mem_cons_self ..)
    by_cases h : a = v
    · subst h; simp
    · have h' : f a ≠ f v := fun e => h (hf haS hv e)
      simp only [beq_iff_eq, h, h', ↓reduceIte]
      rw [idxOf_map_inj f S hf l v (fun w hw => hl w (List.mem_cons_of_mem _ hw)) hv]

theorem normalize_map (f : ℕ → ℕ) (l : List ℕ) (hf : Set.InjOn f {v | v ∈ l}) :
    PartitionAlgebras.normalize (l.map f) = PartitionAlgebras.normalize l := by
  unfold PartitionAlgebras.normalize
  have h := foldl_map_inj f {v | v ∈ l} hf l [] (by simp) (fun v hv => hv)
  simp only [List.map_nil] at h
  simp only [h, List.map_map]
  apply List.map_congr_left
  intro v hv
  simp only [Function.comp_apply]
  apply idxOf_map_inj f {v | v ∈ l} hf _ v _ hv
  -- the first occurrences lie in `l`
  have key : ∀ (l' acc : List ℕ), (∀ w ∈ acc, w ∈ l) → (∀ w ∈ l', w ∈ l) →
      ∀ w ∈ l'.foldl (fun acc v => if v ∈ acc then acc else acc ++ [v]) acc, w ∈ l := by
    intro l'
    induction l' with
    | nil => intro acc hacc _ w hw; exact hacc w hw
    | cons x l' ih =>
      intro acc hacc hl' w hw
      simp only [List.foldl_cons] at hw
      refine ih _ ?_ (fun u hu => hl' u (List.mem_cons_of_mem _ hu)) w hw
      intro u hu
      split_ifs at hu
      · exact hacc u hu
      · rcases List.mem_append.mp hu with hu | hu
        · exact hacc u hu
        · rw [List.mem_singleton.mp hu]; exact hl' x (List.mem_cons_self ..)
  exact key l [] (by simp) (fun w hw => hw)


/-- The identity diagram, which joins each top point `i` to the bottom point `i'`. -/
def idRGS (n : ℕ) : List ℕ := List.range n ++ List.range n

theorem length_idRGS (n : ℕ) : (idRGS n).length = 2 * n := by
  simp [idRGS]; ring

theorem idRGS_getD {n i : ℕ} (hi : i < 2 * n) :
    (idRGS n).getD i 0 = if i < n then i else i - n := by
  unfold idRGS
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h),
      List.getElem_range]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_range,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_range]

theorem RG_range' : ∀ (k s : ℕ) (l : List ℕ), RG (List.range' s k ++ l) s ↔ RG l (s + k)
  | 0, s, l => by simp
  | k + 1, s, l => by
    rw [List.range'_succ, List.cons_append]
    simp only [RG, le_refl, true_and, show max s (s + 1) = s + 1 by omega]
    rw [RG_range' k (s + 1) l, show s + 1 + k = s + (k + 1) by omega]

theorem RG_of_lt : ∀ (l : List ℕ) (m : ℕ), (∀ v ∈ l, v < m) → RG l m
  | [], _, _ => trivial
  | v :: l, m, h => by
    have hv := h v (List.mem_cons_self ..)
    refine ⟨hv.le, ?_⟩
    rw [max_eq_left (by omega)]
    exact RG_of_lt l m (fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem idRGS_mem (n : ℕ) : idRGS n ∈ PartitionAlgebras.diagrams n := by
  rw [PartitionAlgebras.diagrams, mem_rgsAux_iff]
  refine ⟨length_idRGS n, ?_⟩
  unfold idRGS
  rw [List.range_eq_range', RG_range', zero_add, ← List.range_eq_range']
  exact RG_of_lt _ _ (fun v hv => List.mem_range.mp hv)

open Classical in
/-- The least position of a value in `d`. -/
noncomputable def Mn (d : List ℕ) (v : ℕ) : ℕ :=
  if h : ∃ q, d.getD q 0 = v then Nat.find h else 0

theorem Mn_spec (d : List ℕ) (p : ℕ) : d.getD (Mn d (d.getD p 0)) 0 = d.getD p 0 := by
  have h : ∃ q, d.getD q 0 = d.getD p 0 := ⟨p, rfl⟩
  rw [Mn, dite_eq_left h]
  exact Nat.find_spec h

theorem Mn_min (d : List ℕ) {p q : ℕ} (hq : d.getD q 0 = d.getD p 0) : Mn d (d.getD p 0) ≤ q := by
  have h : ∃ q, d.getD q 0 = d.getD p 0 := ⟨p, rfl⟩
  rw [Mn, dite_eq_left h]
  exact Nat.find_min' h hq

/-- The labels after one round with the identity diagram below `d`. -/
noncomputable def t1 (n : ℕ) (d : List ℕ) (p : ℕ) : ℕ :=
  if p < 2 * n then Mn d (d.getD p 0) else p - n

/-- The final labels: the least point of each component. -/
noncomputable def tt (n : ℕ) (d : List ℕ) (p : ℕ) : ℕ :=
  if p < 2 * n then Mn d (d.getD p 0) else Mn d (d.getD (p - n) 0)

theorem linked_iff {n : ℕ} {d : List ℕ} {p q : ℕ} (hp : p < 3 * n) (hq : q < 3 * n) :
    PartitionAlgebras.linked n d (idRGS n) p q = true ↔
      (p < 2 * n ∧ q < 2 * n ∧ d.getD p 0 = d.getD q 0) ∨
        (n ≤ p ∧ n ≤ q ∧ (p = q ∨ p + n = q ∨ q + n = p)) := by
  unfold PartitionAlgebras.linked
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  apply or_congr and_assoc
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [idRGS_getD (by omega), idRGS_getD (by omega)] at h3
    refine ⟨h1, h2, ?_⟩
    split_ifs at h3 <;> omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [idRGS_getD (by omega), idRGS_getD (by omega)]
    split_ifs <;> omega

theorem getD_map_range {N p : ℕ} (u : ℕ → ℕ) (hp : p < N) : ((List.range N).map u).getD p 0 = u p := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, List.getElem_range]

theorem foldl_min_eq (g : ℕ → ℕ) : ∀ (l : List ℕ) (init t0 : ℕ), t0 ≤ init → (∀ q ∈ l, t0 ≤ g q) →
    (t0 = init ∨ ∃ q ∈ l, g q = t0) → l.foldl (fun m q => min m (g q)) init = t0
  | [], init, t0, _, _, h3 => by
    rcases h3 with h | ⟨q, hq, _⟩
    · exact h.symm
    · simp at hq
  | q :: l, init, t0, h1, h2, h3 => by
    rw [List.foldl_cons]
    have hq := h2 q (List.mem_cons_self ..)
    apply foldl_min_eq g l
    · exact le_min h1 hq
    · exact fun q' hq' => h2 q' (List.mem_cons_of_mem _ hq')
    · rcases h3 with h | ⟨q', hq', he⟩
      · left; rw [← h, min_eq_left hq]
      · rcases List.mem_cons.mp hq' with rfl | hq'
        · left; rw [he, min_eq_right h1]
        · right; exact ⟨q', hq', he⟩

theorem comp_succ_getD (n : ℕ) (d₁ d₂ : List ℕ) (f : ℕ) {p : ℕ} (hp : p < 3 * n) :
    (PartitionAlgebras.components n d₁ d₂ (f + 1)).getD p 0 =
      ((List.range (3 * n)).filter fun q => PartitionAlgebras.linked n d₁ d₂ p q).foldl
        (fun m q => min m ((PartitionAlgebras.components n d₁ d₂ f).getD q 0))
        ((PartitionAlgebras.components n d₁ d₂ f).getD p 0) := by
  rw [PartitionAlgebras.components]
  exact getD_map_range _ hp

theorem mem_filter_linked {n : ℕ} {d : List ℕ} {p q : ℕ} (hp : p < 3 * n) :
    q ∈ (List.range (3 * n)).filter (fun q => PartitionAlgebras.linked n d (idRGS n) p q) ↔
      q < 3 * n ∧ ((p < 2 * n ∧ q < 2 * n ∧ d.getD p 0 = d.getD q 0) ∨
        (n ≤ p ∧ n ≤ q ∧ (p = q ∨ p + n = q ∨ q + n = p))) := by
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hq, h⟩
    exact ⟨hq, (linked_iff hp hq).mp h⟩
  · rintro ⟨hq, h⟩
    exact ⟨hq, (linked_iff hp hq).mpr h⟩

theorem tt_eq_of_linked {n : ℕ} {d : List ℕ} {p q : ℕ}
    (h : (p < 2 * n ∧ q < 2 * n ∧ d.getD p 0 = d.getD q 0) ∨
      (n ≤ p ∧ n ≤ q ∧ (p = q ∨ p + n = q ∨ q + n = p))) (hp : p < 3 * n) (hq : q < 3 * n) :
    tt n d q = tt n d p := by
  unfold tt
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3 | h3 | h3⟩
  · rw [ite_eq_left h1, ite_eq_left h2, h3]
  · rw [h3]
  · subst h3
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
  · subst h3
    rw [ite_eq_left (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]

theorem tt_le_t1 (n : ℕ) (d : List ℕ) (p : ℕ) : tt n d p ≤ t1 n d p := by
  unfold tt t1
  split_ifs with h
  · exact le_rfl
  · exact Mn_min d rfl

theorem comp_one (n : ℕ) (d : List ℕ) {p : ℕ} (hp : p < 3 * n) :
    (PartitionAlgebras.components n d (idRGS n) 1).getD p 0 = t1 n d p := by
  rw [comp_succ_getD n d (idRGS n) 0 hp]
  have h0 : ∀ q, q < 3 * n → (PartitionAlgebras.components n d (idRGS n) 0).getD q 0 = q := by
    intro q hq
    rw [PartitionAlgebras.components, List.getD_eq_getElem _ _ (by simpa using hq),
      List.getElem_range]
  rw [h0 p hp]
  apply foldl_min_eq
  · unfold t1; split_ifs
    · exact Mn_min d rfl
    · omega
  · intro q hq
    rw [mem_filter_linked hp] at hq
    rw [h0 q hq.1]
    unfold t1
    rcases hq.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [ite_eq_left h1]; exact Mn_min d h3.symm
    · split_ifs with h
      · exact le_trans (Mn_min d rfl) (by omega)
      · omega
  · right
    unfold t1
    by_cases h : p < 2 * n
    · refine ⟨Mn d (d.getD p 0), ?_, ?_⟩
      · have hle : Mn d (d.getD p 0) ≤ p := Mn_min d rfl
        rw [mem_filter_linked hp]
        exact ⟨by omega, Or.inl ⟨h, by omega, (Mn_spec d p).symm⟩⟩
      · rw [h0 _ (by have := Mn_min d (p := p) rfl; omega), ite_eq_left h]
    · refine ⟨p - n, ?_, ?_⟩
      · rw [mem_filter_linked hp]
        exact ⟨by omega, Or.inr ⟨by omega, by omega, Or.inr (Or.inr (by omega))⟩⟩
      · rw [h0 _ (by omega), ite_eq_right h]

theorem comp_two (n : ℕ) (d : List ℕ) {p : ℕ} (hp : p < 3 * n) :
    (PartitionAlgebras.components n d (idRGS n) 2).getD p 0 = tt n d p := by
  rw [comp_succ_getD n d (idRGS n) 1 hp, comp_one n d hp]
  apply foldl_min_eq
  · exact tt_le_t1 n d p
  · intro q hq
    rw [mem_filter_linked hp] at hq
    rw [comp_one n d hq.1, ← tt_eq_of_linked hq.2 hp hq.1]
    exact tt_le_t1 n d q
  · by_cases h : p < 2 * n
    · left; unfold tt t1; rw [ite_eq_left h, ite_eq_left h]
    · right
      refine ⟨p - n, ?_, ?_⟩
      · rw [mem_filter_linked hp]
        exact ⟨by omega, Or.inr ⟨by omega, by omega, Or.inr (Or.inr (by omega))⟩⟩
      · rw [comp_one n d (by omega)]
        unfold t1 tt
        rw [ite_eq_left (by omega), ite_eq_right h]

theorem comp_ge_two (n : ℕ) (d : List ℕ) :
    ∀ f, ∀ p, p < 3 * n → (PartitionAlgebras.components n d (idRGS n) (f + 2)).getD p 0 = tt n d p
  | 0, p, hp => comp_two n d hp
  | f + 1, p, hp => by
    rw [show f + 1 + 2 = (f + 2) + 1 by omega, comp_succ_getD n d (idRGS n) (f + 2) hp,
      comp_ge_two n d f p hp]
    apply foldl_min_eq
    · exact le_rfl
    · intro q hq
      rw [mem_filter_linked hp] at hq
      rw [comp_ge_two n d f q hq.1, tt_eq_of_linked hq.2 hp hq.1]
    · left; rfl

theorem comp_final (n : ℕ) (d : List ℕ) {p : ℕ} (hp : p < 3 * n) :
    (PartitionAlgebras.components n d (idRGS n) (3 * n)).getD p 0 = tt n d p := by
  obtain ⟨f, hf⟩ : ∃ f, 3 * n = f + 2 := ⟨3 * n - 2, by omega⟩
  rw [hf]
  exact comp_ge_two n d f p hp


theorem outer_id {n : ℕ} {d : List ℕ} (hlen : d.length = 2 * n) :
    PartitionAlgebras.outerLabels n d (idRGS n) = d.map (Mn d) := by
  have hd' : d = (List.range (2 * n)).map (fun i => d.getD i 0) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ h1]
  rw [congrArg (fun l => List.map (Mn d) l) hd']
  unfold PartitionAlgebras.outerLabels
  dsimp only
  rw [List.map_map, two_mul, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro p hp
    rw [List.mem_range] at hp
    rw [comp_final n d (by omega)]
    simp only [Function.comp_apply, tt]
    rw [ite_eq_left (by omega)]
  · apply List.map_congr_left
    intro p hp
    rw [List.mem_range] at hp
    rw [comp_final n d (by omega)]
    simp only [Function.comp_apply, tt]
    rw [ite_eq_right (by omega), show n + n + p - n = n + p by omega]

theorem stack_id {n : ℕ} {d : List ℕ} (hd : d ∈ PartitionAlgebras.diagrams n) :
    PartitionAlgebras.stack n d (idRGS n) = d := by
  rw [PartitionAlgebras.diagrams, mem_rgsAux_iff] at hd
  obtain ⟨hlen, hrg⟩ := hd
  unfold PartitionAlgebras.stack
  rw [outer_id hlen, normalize_map, normalize_RG d hrg]
  intro v hv w hw he
  obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hv
  obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp hw
  have e1 := Mn_spec d i
  have e2 := Mn_spec d k
  rw [List.getD_eq_getElem _ _ hi, hiv] at e1
  rw [List.getD_eq_getElem _ _ hk, hkw] at e2
  rw [← e1, ← e2, he]

theorem middle_id {n : ℕ} {d : List ℕ} (hd : d ∈ PartitionAlgebras.diagrams n) :
    PartitionAlgebras.middleComponents n d (idRGS n) = 0 := by
  rw [PartitionAlgebras.diagrams, mem_rgsAux_iff] at hd
  obtain ⟨hlen, -⟩ := hd
  unfold PartitionAlgebras.middleComponents
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro j hj
  rw [List.mem_range] at hj
  rw [comp_final n d (by omega), outer_id hlen]
  simp only [tt, ite_eq_left (show n + j < 2 * n by omega)]
  intro h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  have hmem : n + j ∈ d.map (Mn d) := by
    refine List.mem_map.mpr ⟨d.getD (n + j) 0, ?_, h1⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  rw [List.contains_iff_mem.mpr hmem] at h2
  exact absurd h2 (by decide)

theorem main (n : ℕ) (F : Type) [Field F] (δ : F) :
    (∑ k ∈ Finset.Icc 0 (2 * n), (∑ j ∈ Finset.Icc 0 k, ((((-(1 : ℚ)) ^ (k - j)) * ((j : ℚ) ^ (2 * n))) / (((Nat.factorial j : ℕ) : ℚ) * ((Nat.factorial (k - j) : ℕ) : ℚ))))) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.partitionAlgebraMultiplication n F δ) : ℕ) : ℚ) := by
  rw [card_diagrams n]
  have hb : bilinearBorderRank (partitionAlgebraMultiplication n F δ) =
      borderRank (PartitionAlgebras.tensor n F δ) := by
    rw [bilinearBorderRank_eq (PartitionAlgebras.basis n F δ) (PartitionAlgebras.basis n F δ)
      (PartitionAlgebras.basis n F δ)]
    exact congrArg borderRank (StructAlg.structureTensor_basis (T := PartitionAlgebras.tensor n F δ))
  rw [hb]
  have hmem := idRGS_mem n
  let i0 : Fin (PartitionAlgebras.diagrams n).length :=
    ⟨(PartitionAlgebras.diagrams n).idxOf (idRGS n), List.idxOf_lt_length_of_mem hmem⟩
  have hi0 : PartitionAlgebras.diagram n i0 = idRGS n := by
    simp only [PartitionAlgebras.diagram, i0]
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]
  have hdmem : ∀ o : Fin (PartitionAlgebras.diagrams n).length,
      PartitionAlgebras.diagram n o ∈ PartitionAlgebras.diagrams n := by
    intro o
    simp only [PartitionAlgebras.diagram]
    rw [List.getD_eq_getElem _ _ o.2]
    exact List.getElem_mem _
  have hinj : ∀ o o' : Fin (PartitionAlgebras.diagrams n).length,
      PartitionAlgebras.diagram n o = PartitionAlgebras.diagram n o' → o = o' := by
    intro o o' h
    simp only [PartitionAlgebras.diagram] at h
    rw [List.getD_eq_getElem _ _ o.2, List.getD_eq_getElem _ _ o'.2] at h
    exact Fin.ext ((List.Nodup.getElem_inj_iff
      (nodup_rgsAux (2 * n) 0 : (PartitionAlgebras.diagrams n).Nodup)).mp h)
  have h := le_borderRank_of_selection_third (PartitionAlgebras.tensor n F δ) (fun c => (c, i0)) (by
    intro o o'
    simp only [PartitionAlgebras.tensor, hi0, stack_id (hdmem o'), middle_id (hdmem o'), pow_zero]
    by_cases ho : o = o'
    · subst ho
      simp
    · rw [ite_eq_right (fun e => ho (hinj _ _ e).symm), ite_eq_right ho])
  exact_mod_cast h

end PartitionAlgebras.R022829