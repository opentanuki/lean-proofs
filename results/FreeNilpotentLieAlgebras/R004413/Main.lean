import Catalogue.FreeNilpotentLieAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.List.Nodup
import OpenTanuki.Catalogue.SignedPattern
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Bilinear.NaiveBounds
import Catalogue.RankHelpers.BilinearQuantities
import Catalogue.Properties.Families.JordanAlgebras

namespace FreeNilpotentLieAlgebras.R004413
open OpenTanuki Catalogue

/-! In the Hall basis of `𝔣_{r,2}` the bracket has the outputs `z_pq := x_p y_q - x_q y_p` for
`p < q`. With the `r(r-1)/2 + r - 1` products `P_pq := (x_p + x_q)(y_q - y_p)` and
`N_m := (x_0 - x_m)(y_m + y_0)` for `m ≥ 1`, and `D_m := (P_0m - N_m)/2 = x_m y_m - x_0 y_0`,
every output is `z_pq = P_pq + D_p - D_q` (with `D_0 := 0`), so the rank is at most
`r(r-1)/2 + r - 1` over every field in which `2 ≠ 0`. -/

open FreeNilpotentLieAlgebras

/-- The letters `x_1, …, x_r`. -/
def leaves (r : ℕ) : List Tree := (List.range r).map Tree.leaf

/-- The brackets `[x_p, x_q]` with `p < q`. -/
def pairs (r : ℕ) : List Tree := newOfDegree (leaves r) 2

theorem mem_leaves {r : ℕ} {t : Tree} : t ∈ leaves r ↔ ∃ p, p < r ∧ t = .leaf p := by
  simp only [leaves, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩

theorem nodup_leaves (r : ℕ) : (leaves r).Nodup :=
  (List.nodup_range).map (fun a b h => by cases h; rfl)

theorem length_leaves (r : ℕ) : (leaves r).length = r := by simp [leaves]

theorem getElem_leaves {r p : ℕ} (hp : p < (leaves r).length) : (leaves r)[p] = .leaf p := by
  simp [leaves]

theorem idxOf_leaf {r p : ℕ} (hp : p < r) : (leaves r).idxOf (.leaf p) = p := by
  have h := List.get_idxOf (nodup_leaves r) ⟨p, by rw [length_leaves]; exact hp⟩
  simpa [getElem_leaves] using h

theorem deg_of_mem_newOfDegree {L : List Tree} {d : ℕ} {t : Tree} (h : t ∈ newOfDegree L d) :
    t.deg = d := by
  simp only [newOfDegree, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨a, -, b, -, hb⟩ := h
  split_ifs at hb with hc
  cases hb
  exact hc.1

theorem mem_pairs {r : ℕ} {t : Tree} :
    t ∈ pairs r ↔ ∃ p q, p < q ∧ q < r ∧ t = .node (.leaf p) (.leaf q) := by
  simp only [pairs, newOfDegree, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨p, hp, rfl⟩ := mem_leaves.mp ha
    obtain ⟨q, hq, rfl⟩ := mem_leaves.mp hb
    split_ifs at hab with hc
    cases hab
    rw [idxOf_leaf hp, idxOf_leaf hq] at hc
    exact ⟨p, q, hc.2.1, hq, rfl⟩
  · rintro ⟨p, q, hpq, hq, rfl⟩
    refine ⟨.leaf p, mem_leaves.mpr ⟨p, by omega, rfl⟩, .leaf q, mem_leaves.mpr ⟨q, hq, rfl⟩, ?_⟩
    simp [Tree.deg, secondOK, idxOf_leaf (show p < r by omega), idxOf_leaf hq, hpq]

theorem hallList_two (r : ℕ) : hallList r 2 = leaves r ++ pairs r := by
  have h1 : hallList r 2 = ((leaves r ++ pairs r) ++ newOfDegree (leaves r ++ pairs r) 3).filter
      (fun t => decide (t.deg ≤ 2)) := rfl
  rw [h1, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
  · intro t ht
    rw [deg_of_mem_newOfDegree ht]
    decide
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨p, -, rfl⟩ := mem_leaves.mp h
      simp [Tree.deg]
    · rw [pairs] at h
      rw [deg_of_mem_newOfDegree h]
      decide

theorem deg_pos (t : Tree) : 1 ≤ t.deg := by
  induction t with
  | leaf _ => simp [Tree.deg]
  | node a b iha _ => simp only [Tree.deg]; omega

theorem idxOf_hall_leaf {r p : ℕ} (hp : p < r) : (hallList r 2).idxOf (.leaf p) = p := by
  rw [hallList_two, List.idxOf_append_of_mem (mem_leaves.mpr ⟨p, hp, rfl⟩), idxOf_leaf hp]

theorem length_hall (r : ℕ) : (hallList r 2).length = r + (pairs r).length := by
  rw [hallList_two, List.length_append, length_leaves]

theorem getD_hall_lt {r i : ℕ} (hi : i < r) : (hallList r 2).getD i (.leaf 0) = .leaf i := by
  rw [hallList_two, List.getD_eq_getElem _ _ (by rw [List.length_append, length_leaves]; omega),
    List.getElem_append_left (by rw [length_leaves]; exact hi), getElem_leaves]

theorem getD_hall_ge {r i : ℕ} (hi : r ≤ i) (hl : i < (hallList r 2).length) :
    ∃ p q, p < q ∧ q < r ∧ (hallList r 2).getD i (.leaf 0) = .node (.leaf p) (.leaf q) := by
  have hl' := hl
  rw [length_hall] at hl'
  have hm : (hallList r 2).getD i (.leaf 0) ∈ pairs r := by
    rw [List.getD_eq_getElem _ _ hl]
    simp only [hallList_two]
    rw [List.getElem_append_right (by rw [length_leaves]; exact hi)]
    exact List.getElem_mem _
  exact mem_pairs.mp hm

/-- The bracket of two letters. -/
theorem bracket_leaf (r f p q : ℕ) (hp : p < r) (hq : q < r) :
    bracket (hallList r 2) 2 (f + 2) (.leaf p) (.leaf q) =
      if p < q then [(.node (.leaf p) (.leaf q), 1)]
      else if q < p then [(.node (.leaf q) (.leaf p), -1)] else [] := by
  rcases lt_trichotomy p q with h | rfl | h
  · simp [bracket, Tree.deg, idxOf_hall_leaf hp, idxOf_hall_leaf hq, h.ne, Nat.not_lt.mpr h.le, h]
  · simp [bracket]
  · simp [bracket, Tree.deg, idxOf_hall_leaf hp, idxOf_hall_leaf hq, h.ne, h.ne', h,
      Nat.not_lt.mpr h.le]

/-- Brackets of degree above two vanish. -/
theorem bracket_deg (r f : ℕ) (a b : Tree) (h : 2 < a.deg + b.deg) :
    bracket (hallList r 2) 2 (f + 1) a b = [] := by
  simp [bracket, h]

/-- The structure constants of `𝔣_{r,2}`: `[x_p, x_q] = [x_p, x_q]` and `[x_q, x_p] = -[x_p, x_q]`
for `p < q`, and all other brackets of basis elements vanish. -/
theorem tensor_two (r : ℕ) (R : Type*) [CommRing R] (i j k : Fin (hallList r 2).length) :
    FreeNilpotentLieAlgebras.tensor r 2 R i j k =
      if (i : ℕ) < j ∧ (j : ℕ) < r ∧
          (hallList r 2).getD k (.leaf 0) = .node (.leaf i) (.leaf j) then 1
      else if (j : ℕ) < i ∧ (i : ℕ) < r ∧
          (hallList r 2).getD k (.leaf 0) = .node (.leaf j) (.leaf i) then -1
      else 0 := by
  have hlen := k.isLt
  obtain ⟨f, hf⟩ : ∃ f, ((hallList r 2).length + 1) ^ 2 = f + 2 := ⟨((hallList r 2).length + 1) ^ 2 - 2, by
    have : 1 ≤ (hallList r 2).length := by omega
    have h2 : 2 ≤ ((hallList r 2).length + 1) ^ 2 := by nlinarith
    omega⟩
  simp only [FreeNilpotentLieAlgebras.tensor, hf]
  by_cases hi : (i : ℕ) < r
  · by_cases hj : (j : ℕ) < r
    · rw [getD_hall_lt hi, getD_hall_lt hj, bracket_leaf r f i j hi hj]
      rw [List.getD_eq_getElem _ _ k.isLt]
      rcases lt_trichotomy (i : ℕ) j with h | h | h
      · by_cases hk : (hallList r 2)[(k : ℕ)] = .node (.leaf i) (.leaf j)
        · simp [h, hj, hk]
        · simp [h, hj, hk, not_lt.mpr h.le, Ne.symm hk]
      · simp [h]
      · by_cases hk : (hallList r 2)[(k : ℕ)] = .node (.leaf j) (.leaf i)
        · simp [h, hi, hk, not_lt.mpr h.le]
        · simp [h, hi, hk, not_lt.mpr h.le, Ne.symm hk]
    · obtain ⟨p, q, -, -, hb⟩ := getD_hall_ge (not_lt.mp hj) j.isLt
      rw [hb, show f + 2 = (f + 1) + 1 by ring, bracket_deg]
      · simp only [List.filter_nil, List.map_nil, List.sum_nil]
        split_ifs with h1 h2
        · exact absurd h1.2.1 hj
        · exact absurd (h2.1.trans hi) hj
        · rfl
      · have := deg_pos ((hallList r 2).getD i (.leaf 0)); simp only [Tree.deg]; omega
  · obtain ⟨p, q, -, -, ha⟩ := getD_hall_ge (not_lt.mp hi) i.isLt
    rw [ha, show f + 2 = (f + 1) + 1 by ring, bracket_deg]
    · simp only [List.filter_nil, List.map_nil, List.sum_nil]
      split_ifs with h1 h2
      · exact absurd (h1.1.trans h1.2.1) hi
      · exact absurd h2.2.1 hi
      · rfl
    · have := deg_pos ((hallList r 2).getD j (.leaf 0)); simp only [Tree.deg]; omega

theorem countP_range (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
    (List.range m).countP (fun q => decide (P q)) = ((Finset.range m).filter P).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : P m
    · simp [h, Finset.card_insert_of_notMem]
    · simp [h]

theorem listSum_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- There are `r(r-1)/2` brackets `[x_p, x_q]` with `p < q`. -/
theorem length_pairs (r : ℕ) : (pairs r).length = r * (r - 1) / 2 := by
  simp only [pairs, newOfDegree, List.length_flatMap, List.length_filterMap_eq_countP]
  have h1 : ∀ a ∈ leaves r, (leaves r).countP (fun b => (if a.deg + b.deg = 2 ∧
      (leaves r).idxOf a < (leaves r).idxOf b ∧ secondOK (leaves r) a b = true then
        some (FreeNilpotentLieAlgebras.Tree.node a b) else none).isSome) =
      r - 1 - (leaves r).idxOf a := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_leaves.mp ha
    rw [idxOf_leaf hp, leaves, List.countP_map]
    rw [List.countP_congr (q := fun q => decide (p < q))]
    · rw [countP_range, show (Finset.range r).filter (fun q => p < q) = Finset.Ioo p r by
        ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]; omega]
      rw [Nat.card_Ioo]
      omega
    · intro q hq
      rw [List.mem_range] at hq
      have e : (List.map FreeNilpotentLieAlgebras.Tree.leaf (List.range r)).idxOf (.leaf q) = q :=
        idxOf_leaf hq
      simp [Tree.deg, secondOK, e]
  rw [List.map_congr_left h1, leaves, List.map_map]
  rw [List.map_congr_left (g := fun p => r - 1 - p) (fun p hp => by
    rw [List.mem_range] at hp
    have e : (List.map FreeNilpotentLieAlgebras.Tree.leaf (List.range r)).idxOf (.leaf p) = p :=
      idxOf_leaf hp
    simp [Function.comp, e])]
  rw [listSum_range, Finset.sum_range_reflect (fun p => p) r, Finset.sum_range_id]

/-- The sign pattern of the structure constants of `𝔣_{r,2}`. -/
def signs (r : ℕ) (i j k : Fin (hallList r 2).length) : Option Bool :=
  if (i : ℕ) < j ∧ (j : ℕ) < r ∧
      (hallList r 2).getD k (.leaf 0) = .node (.leaf i) (.leaf j) then some false
  else if (j : ℕ) < i ∧ (i : ℕ) < r ∧
      (hallList r 2).getD k (.leaf 0) = .node (.leaf j) (.leaf i) then some true
  else none

theorem tensor_eq_ofSigns (r : ℕ) (R : Type*) [CommRing R] :
    FreeNilpotentLieAlgebras.tensor r 2 R = Tensor.ofSigns (signs r) := by
  funext i j k
  rw [tensor_two]
  simp only [Tensor.ofSigns, signs]
  split_ifs <;> rfl

theorem sum_tail (r len : ℕ) (_h : r ≤ len) :
    (∑ k : Fin len, if r ≤ (k : ℕ) then 3 else 0) = 3 * (len - r) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if r ≤ k then 3 else 0) len, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    show (Finset.range len).filter (fun k => r ≤ k) = Finset.Ico r len by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
    Nat.card_Ico, mul_comm]

theorem signCost_le (r : ℕ) : signCost (signs r) ≤ 3 * (pairs r).length := by
  classical
  unfold signCost
  have hlen := length_hall r
  have h : ∀ k : Fin (hallList r 2).length,
      2 * (signSupport (signs r) k).card - 1 ≤ if r ≤ (k : ℕ) then 3 else 0 := by
    intro k
    by_cases hk : r ≤ (k : ℕ)
    · obtain ⟨p, q, hpq, hq, he⟩ := getD_hall_ge hk k.isLt
      have hp' : p < (hallList r 2).length := by omega
      have hq' : q < (hallList r 2).length := by omega
      have hsub : signSupport (signs r) k ⊆
          {((⟨p, hp'⟩ : Fin _), (⟨q, hq'⟩ : Fin _)), (⟨q, hq'⟩, ⟨p, hp'⟩)} := by
        intro x hx
        simp only [signSupport, Finset.mem_filter, Finset.mem_univ, true_and, signs, he,
          FreeNilpotentLieAlgebras.Tree.node.injEq, FreeNilpotentLieAlgebras.Tree.leaf.injEq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        split_ifs at hx with h1 h2
        · left
          exact Prod.ext (Fin.ext h1.2.2.1.symm) (Fin.ext h1.2.2.2.symm)
        · right
          exact Prod.ext (Fin.ext h2.2.2.2.symm) (Fin.ext h2.2.2.1.symm)
        · simp at hx
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le ((⟨p, hp'⟩ : Fin _), (⟨q, hq'⟩ : Fin _))
        {((⟨q, hq'⟩ : Fin _), (⟨p, hp'⟩ : Fin _))}
      rw [Finset.card_singleton] at h2
      simp only [hk, ↓reduceIte]
      omega
    · have he := getD_hall_lt (not_le.mp hk)
      have : signSupport (signs r) k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [signSupport, Finset.mem_filter, Finset.mem_univ, signs, he,
          reduceCtorEq, and_false, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hx
      rw [this]
      simp [hk]
  calc ∑ k, (2 * (signSupport (signs r) k).card - 1)
      ≤ ∑ k : Fin (hallList r 2).length, if r ≤ (k : ℕ) then 3 else 0 :=
        Finset.sum_le_sum fun k _ => h k
    _ = 3 * (pairs r).length := by rw [sum_tail r _ (by omega), hlen]; congr 1; omega

theorem signs_pos (r : ℕ) (o : Fin (hallList r 2).length) (h : (signSupport (signs r) o).Nonempty) :
    ∃ q : Fin (hallList r 2).length × Fin (hallList r 2).length, signs r q.1 q.2 o = some false := by
  classical
  obtain ⟨x, hx⟩ := h
  simp only [signSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  unfold signs at hx
  split_ifs at hx with h1 h2
  · exact ⟨x, by simp only [signs, h1, and_self, ↓reduceIte]⟩
  · exact ⟨(x.2, x.1), by simp only [signs, h2, and_self, ↓reduceIte]⟩
  · simp at hx

/-- `r(r-1)/2` as a rational number. -/
theorem cast_pairs (r : ℕ) (hr : 1 ≤ r) :
    (((pairs r).length : ℕ) : ℚ) = (r : ℚ) * ((r : ℚ) - 1) / 2 := by
  rw [length_pairs, Nat.cast_div (Nat.even_mul_pred_self r).two_dvd (by norm_num),
    Nat.cast_mul, Nat.cast_sub hr]
  push_cast
  ring

theorem nodup_pairs (r : ℕ) : (pairs r).Nodup := by
  unfold pairs newOfDegree
  rw [List.nodup_flatMap]
  constructor
  · intro a _
    refine (nodup_leaves r).filterMap ?_
    intro b b' t hb hb'
    split_ifs at hb hb'
    all_goals simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at hb hb'
    subst hb
    simp only [FreeNilpotentLieAlgebras.Tree.node.injEq] at hb'
    exact hb'.2.symm
  · refine (nodup_leaves r).imp ?_
    intro a a' hne
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro t ht ht'
    simp only [List.mem_filterMap] at ht ht'
    obtain ⟨b, -, hb⟩ := ht
    obtain ⟨b', -, hb'⟩ := ht'
    split_ifs at hb hb'
    all_goals simp only [Option.some.injEq] at hb hb'
    subst hb
    simp only [FreeNilpotentLieAlgebras.Tree.node.injEq] at hb'
    exact hne hb'.1.symm

theorem nodup_hall (r : ℕ) : (hallList r 2).Nodup := by
  rw [hallList_two, List.nodup_append]
  refine ⟨nodup_leaves r, nodup_pairs r, ?_⟩
  intro a ha b hb
  obtain ⟨p, -, rfl⟩ := mem_leaves.mp ha
  obtain ⟨q, q', -, -, rfl⟩ := mem_pairs.mp hb
  simp

/-- The letters of the bracket at the position `k`. -/
def pq (r k : ℕ) : ℕ × ℕ :=
  match (hallList r 2).getD k (.leaf 0) with
  | .node (.leaf p) (.leaf q) => (p, q)
  | _ => (0, 0)

theorem pq_spec {r k : ℕ} (hk : r ≤ k) (hl : k < (hallList r 2).length) :
    (pq r k).1 < (pq r k).2 ∧ (pq r k).2 < r ∧
      (hallList r 2).getD k (.leaf 0) = .node (.leaf (pq r k).1) (.leaf (pq r k).2) := by
  obtain ⟨p, q, hpq, hq, he⟩ := getD_hall_ge hk hl
  have : pq r k = (p, q) := by simp only [pq, he]
  rw [this]
  exact ⟨hpq, hq, he⟩

theorem ofSigns_int (r : ℕ) (F : Type*) [Field F] (i j o : Fin (hallList r 2).length) :
    (Tensor.ofSigns (signs r) : Tensor _ _ _ F) i j o =
      ((Tensor.ofSigns (signs r) : Tensor _ _ _ ℤ) i j o : F) := by
  simp only [Tensor.ofSigns]
  split <;> simp

/-- The `r(r-1)/2` brackets `[x_p, x_q]` are linearly independent outputs. -/
theorem pairs_le_totalComplexity (r : ℕ) (F : Type*) [Field F] :
    (pairs r).length ≤ StraightLine.totalComplexity
      (Tensor.ofSigns (signs r) : Tensor _ _ _ F).bilinearPolynomial := by
  classical
  have hlen := length_hall r
  have hnd := nodup_hall r
  refine Tensor.le_totalComplexity_of_intWitnesses F (Tensor.ofSigns (signs r)) _ (ofSigns_int r F)
    (d := (pairs r).length) (fun a => r + a) (fun a => (pq r (r + a)).1)
    (fun a => (pq r (r + a)).2) ?_ ?_
  · intro a b hab
    obtain ⟨h1, h2, h3⟩ := pq_spec (r := r) (k := r + a) (by omega) (by omega)
    have hb : r + (b : ℕ) < (hallList r 2).length := by omega
    rw [Tensor.entryNat, dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega, hb⟩)]
    simp only [Tensor.ofSigns, signs]
    have hne : (hallList r 2).getD (r + b) (.leaf 0) ≠ (hallList r 2).getD (r + a) (.leaf 0) := by
      rw [List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ (by omega)]
      intro h
      have := (hnd.getElem_inj_iff).mp h
      exact hab (Fin.ext (by omega)).symm
    split_ifs with c1 c2
    · exact absurd (c1.2.2.trans h3.symm) hne
    · omega
    · rfl
  · intro a
    obtain ⟨h1, h2, h3⟩ := pq_spec (r := r) (k := r + a) (by omega) (by omega)
    left
    rw [Tensor.entryNat, dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega, by omega⟩)]
    simp only [Tensor.ofSigns, signs]
    simp only [h1, h2, h3, and_self, ↓reduceIte]

theorem T_leaf (r : ℕ) (K : Type*) [Field K] (o : Fin (hallList r 2).length) (ho : (o : ℕ) < r)
    (i j : Fin (hallList r 2).length) : FreeNilpotentLieAlgebras.tensor r 2 K i j o = 0 := by
  rw [tensor_two, getD_hall_lt ho]
  simp

theorem T_pair (r : ℕ) (K : Type*) [Field K] (o : Fin (hallList r 2).length) (ho : r ≤ (o : ℕ))
    (i j : Fin (hallList r 2).length) : FreeNilpotentLieAlgebras.tensor r 2 K i j o =
      (if (i : ℕ) = (pq r o).1 ∧ (j : ℕ) = (pq r o).2 then 1 else 0) -
        (if (i : ℕ) = (pq r o).2 ∧ (j : ℕ) = (pq r o).1 then 1 else 0) := by
  obtain ⟨h1, h2, h3⟩ := pq_spec ho o.isLt
  rw [tensor_two, h3]
  simp only [FreeNilpotentLieAlgebras.Tree.node.injEq, FreeNilpotentLieAlgebras.Tree.leaf.injEq]
  split_ifs <;> (try simp only [sub_zero, zero_sub, sub_self]) <;> omega

/-- The coordinate with index `p`, zero beyond the dimension. -/
noncomputable def co (r : ℕ) (K : Type*) [Field K] (p : ℕ) :
    FreeNilpotentLieAlgebras r 2 K →ₗ[K] K :=
  if h : p < (hallList r 2).length then StructAlg.basis.coord ⟨p, h⟩ else 0

theorem co_apply (r : ℕ) (K : Type*) [Field K] (p : ℕ) (h : p < (hallList r 2).length)
    (x : FreeNilpotentLieAlgebras r 2 K) : co r K p x = x ⟨p, h⟩ := by
  simp [co, h, Module.Basis.coord_apply]

/-- The output vector of the product for the pair `e`. -/
noncomputable def cP (r : ℕ) (K : Type*) [Field K] (e : ℕ × ℕ) : FreeNilpotentLieAlgebras r 2 K :=
  fun o => if r ≤ (o : ℕ) then
    (if e = pq r o then 1 else 0) + (1 / 2 : K) * (if e = (0, (pq r o).1) then 1 else 0) -
      (1 / 2 : K) * (if e = (0, (pq r o).2) then 1 else 0) else 0

/-- The output vector of the product `(x_0 - x_m)(y_m + y_0)`. -/
noncomputable def cN (r : ℕ) (K : Type*) [Field K] (m : ℕ) : FreeNilpotentLieAlgebras r 2 K :=
  fun o => if r ≤ (o : ℕ) then
    -(1 / 2 : K) * ((if m = (pq r o).1 then 1 else 0) - (if m = (pq r o).2 then 1 else 0)) else 0

theorem lhs_eval (r : ℕ) (K : Type*) [Field K] (x y : FreeNilpotentLieAlgebras r 2 K) (p q : ℕ)
    (hp : p < (hallList r 2).length) (hq : q < (hallList r 2).length) :
    (∑ i : Fin (hallList r 2).length, ∑ j : Fin (hallList r 2).length,
      ((if (i : ℕ) = p ∧ (j : ℕ) = q then 1 else 0) - (if (i : ℕ) = q ∧ (j : ℕ) = p then 1 else 0)) *
        x i * y j) = co r K p x * co r K q y - co r K q x * co r K p y := by
  have e1 : ∀ i j : Fin (hallList r 2).length, ((i : ℕ) = p ∧ (j : ℕ) = q) ↔
      (i = ⟨p, hp⟩ ∧ j = ⟨q, hq⟩) := by simp [Fin.ext_iff]
  have e2 : ∀ i j : Fin (hallList r 2).length, ((i : ℕ) = q ∧ (j : ℕ) = p) ↔
      (i = ⟨q, hq⟩ ∧ j = ⟨p, hp⟩) := by simp [Fin.ext_iff]
  simp only [e1, e2, sub_mul, Finset.sum_sub_distrib, ite_and, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨p, hp⟩ (fun i _ hi => by simp [hi]) (by simp),
    Finset.sum_eq_single ⟨q, hq⟩ (fun i _ hi => by simp [hi]) (by simp)]
  simp [co_apply r K p hp, co_apply r K q hq]

theorem sum_apply' (r : ℕ) (K : Type*) [Field K] {ι : Type*} (s : Finset ι)
    (f : ι → FreeNilpotentLieAlgebras r 2 K) (o : Fin (hallList r 2).length) :
    (∑ t ∈ s, f t) o = ∑ t ∈ s, f t o := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, StructAlg.add_apply, ih]

open Catalogue.Properties.JordanAlgebras in
/-- With `P_pq := (x_p + x_q)(y_q - y_p)` and `N_m := (x_0 - x_m)(y_m + y_0)`, the bracket is
`[x_p, x_q] ↦ P_pq + (P_0p - N_p)/2 - (P_0q - N_q)/2` (the middle term only for `p ≥ 1`). -/
theorem bracket_eq_sum (r : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (x y : FreeNilpotentLieAlgebras r 2 K) :
    freeNilpotentLieBracket r 2 K x y =
      ∑ t ∈ (upperPairs r).toFinset.disjSum (Finset.Ico 1 r),
        (Sum.elim (fun e => co r K e.1 + co r K e.2) (fun m => co r K 0 - co r K m) t x *
          Sum.elim (fun e => co r K e.2 - co r K e.1) (fun m => co r K m + co r K 0) t y) •
          Sum.elim (cP r K) (cN r K) t := by
  have hlen := length_hall r
  apply StructAlg.ext
  intro o
  rw [freeNilpotentLieBracket, LinearMap.mul_apply', StructAlg.mul_apply, sum_apply',
    Finset.sum_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, StructAlg.smul_apply]
  by_cases ho : r ≤ (o : ℕ)
  · obtain ⟨h1, h2', h3⟩ := pq_spec ho o.isLt
    set p' := (pq r o).1 with hp'
    set q' := (pq r o).2 with hq'
    simp only [cP, cN, ho, ↓reduceIte, T_pair r K o ho]
    simp only [mul_add, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq']
    rw [lhs_eval r K x y _ _ (by omega) (by omega)]
    have hm1 : pq r o ∈ (upperPairs r).toFinset := by
      have := mem_upperPairs.mpr ⟨h1, h2'⟩
      rw [Prod.mk.eta] at this
      exact List.mem_toFinset.mpr this
    have hm3 : (0, (pq r o).2) ∈ (upperPairs r).toFinset :=
      List.mem_toFinset.mpr (mem_upperPairs.mpr ⟨by omega, h2'⟩)
    have hm5 : (pq r o).2 ∈ Finset.Ico 1 r := Finset.mem_Ico.mpr ⟨by omega, h2'⟩
    simp only [hm1, hm3, hm5, ↓reduceIte, LinearMap.add_apply, LinearMap.sub_apply]
    by_cases hp0 : (pq r o).1 = 0
    · have hm2 : (0, (pq r o).1) ∉ (upperPairs r).toFinset := by
        rw [List.mem_toFinset, mem_upperPairs]; omega
      have hm4 : (pq r o).1 ∉ Finset.Ico 1 r := by rw [Finset.mem_Ico]; omega
      simp only [hm2, hm4, ↓reduceIte]
      rw [hp0]
      field_simp
      ring
    · have hm2 : (0, (pq r o).1) ∈ (upperPairs r).toFinset :=
        List.mem_toFinset.mpr (mem_upperPairs.mpr ⟨by omega, by omega⟩)
      have hm4 : (pq r o).1 ∈ Finset.Ico 1 r := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      simp only [hm2, hm4, ↓reduceIte]
      field_simp
      ring
  · have hl : (o : ℕ) < r := by omega
    simp only [T_leaf r K o hl, cP, cN, ho, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero]

open Catalogue.Properties.JordanAlgebras in
/-- The bracket of `𝔣_{r,2}` has rank at most `r(r-1)/2 + r - 1` when `2 ≠ 0`. -/
theorem rank_le (r : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    bilinearRank (freeNilpotentLieBracket r 2 K) ≤ r * (r - 1) / 2 + (r - 1) := by
  classical
  have h := bilinearRank_le_card_of_eq_sum ((upperPairs r).toFinset.disjSum (Finset.Ico 1 r))
    (f := freeNilpotentLieBracket r 2 K)
    (Sum.elim (fun e => co r K e.1 + co r K e.2) (fun m => co r K 0 - co r K m))
    (Sum.elim (fun e => co r K e.2 - co r K e.1) (fun m => co r K m + co r K 0))
    (Sum.elim (cP r K) (cN r K)) (bracket_eq_sum r K h2)
  rw [Finset.card_disjSum, List.toFinset_card_of_nodup (nodup_upperPairs r), Nat.card_Ico] at h
  have := length_upperPairs r
  omega

theorem cast_value (r : ℕ) (hr : 1 ≤ r) :
    ((r * (r - 1) / 2 + (r - 1) : ℕ) : ℚ) = (r : ℚ) * ((r : ℚ) - 1) / 2 + r - 1 := by
  rw [Nat.cast_add, Nat.cast_div (Nat.even_mul_pred_self r).two_dvd (by norm_num), Nat.cast_mul,
    Nat.cast_sub hr]
  push_cast
  ring

theorem main (r : ℕ) (h_r : 2 ≤ r) :
    ((OpenTanuki.bilinearBorderRank (Catalogue.freeNilpotentLieBracket r 2 ℂ) : ℕ) : ℚ) ≤ (((((r : ℚ) * ((r : ℚ) - (1 : ℚ))) / (2 : ℚ)) + (r : ℚ)) - (1 : ℚ)) := by
  have h := rank_le r ℂ two_ne_zero
  have hb := bilinearBorderRank_le_bilinearRank (freeNilpotentLieBracket r 2 ℂ)
  rw [← cast_value r (by omega)]
  exact_mod_cast hb.trans h

end FreeNilpotentLieAlgebras.R004413