import Catalogue.FreeNilpotentLieAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.List.Nodup
import OpenTanuki.Catalogue.SignedPattern
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Bilinear.NaiveBounds
import Catalogue.RankHelpers.BilinearQuantities
import Catalogue.Properties.Families.JordanAlgebras
import OpenTanuki.Bilinear.Substitution
import OpenTanuki.Border.KoszulDegree
import OpenTanuki.Border.Transform

/-! The degree-one Koszul flattening of the bracket of `𝔣_{r,2}`, restricted to the letters in the
first and the third factor and to the brackets in the second, with the wedge acting on the first
factor. Its rows `({i}, [x_p, x_q])` and columns `({u, v}, j)` both number `r · r(r-1)/2`, and with
rows and columns matched as `({i}, P) ↔ (P, i)` the square matrix `M` satisfies `M² = M + 2`: on a
row with `i ∈ P` it is `-1`, and on the three rows and columns of a set `{a < b < c}` it is
`[[0, -1, 1], [-1, 0, -1], [1, -1, 0]]`. So `M` is invertible, and since pure tensors have rank at
most `r - 1`, the border rank is at least `r · r(r-1)/2 / (r - 1) = r²/2`. -/

namespace FreeNilpotentLieAlgebras.R004412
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


section Alternating

variable {F : Type*} [Field F] {M P : Type*} [AddCommGroup M] [Module F M] [Module.Finite F M]
  [AddCommGroup P] [Module F P] [Module.Finite F P]

open Module in
/-- A lower bound for alternating bilinear maps. Let the values `f (g j)` be linearly independent,
and let every subspace of codimension at most `k` contain `u, v` with `f u v ≠ 0`. Take a
decomposition into `R` products and a maximal linearly independent set `S` of its output vectors;
then `|S| ≥ |κ|`. The other `R - |S|` products vanish on a subspace of codimension at most `R - |S|`;
on it, the alternating identities `f u u = f v v = f u v + f v u = 0` force every product of `S` to
vanish at `(u, v)`, so `R - |S| > k`. -/
theorem alt_lower (f : M →ₗ[F] M →ₗ[F] P) (halt : ∀ x, f x x = 0) {κ : Type*} [Fintype κ]
    (g : κ → M × M) (hg : LinearIndependent F (fun j => f (g j).1 (g j).2)) (k : ℕ)
    (hk : ∀ K : Submodule F M, finrank F M ≤ finrank F K + k → ∃ u ∈ K, ∃ v ∈ K, f u v ≠ 0) :
    Fintype.card κ + k + 1 ≤ bilinearRank f := by
  classical
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  obtain ⟨t, -, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := F) (v := c)
    (linearIndepOn_empty F c) (Set.empty_subset (Set.univ : Set (Fin (bilinearRank f))))
  let s : Finset (Fin (bilinearRank f)) := Finset.univ.filter (· ∈ t)
  have hst : (s : Set (Fin (bilinearRank f))) = t := by ext i; simp [s]
  rw [← hst] at hli hspan
  -- the values lie in the span of the selected outputs
  have hcard : Fintype.card κ ≤ s.card := by
    have hr : Set.range (fun j => f (g j).1 (g j).2) ≤
        Submodule.span F ((s.image c : Finset P) : Set P) := by
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe]
      rw [h]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      have : c i ∈ c '' Set.univ := ⟨i, Set.mem_univ _, rfl⟩
      have h' := hspan this
      rwa [Finset.coe_image]
    have := linearIndependent_le_span_aux' _ hg _ hr
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at this
    exact this.trans Finset.card_image_le
  -- the remaining products vanish on a subspace of small codimension
  let u : Finset (Fin (bilinearRank f)) := Finset.univ \ s
  let φ : M →ₗ[F] (u → F) := LinearMap.pi fun i : u => a i
  let K := LinearMap.ker φ
  have hK : ∀ x ∈ K, ∀ i ∉ s, a i x = 0 := fun x hx i hi => by
    have := congrFun (LinearMap.mem_ker.mp hx) ⟨i, by simp [u, hi]⟩
    simpa [φ] using this
  have hdim : finrank F M ≤ finrank F K + u.card := by
    show finrank F M ≤ finrank F (LinearMap.ker φ) + u.card
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : finrank F (LinearMap.range φ) ≤ u.card := by
      have := Submodule.finrank_le (LinearMap.range φ)
      simpa using this
    omega
  have hsum : ∀ x ∈ K, ∀ y, f x y = ∑ i ∈ s, (a i x * b i y) • c i := by
    intro x hx y
    rw [h, ← Finset.sum_sdiff (Finset.subset_univ s)]
    rw [Finset.sum_eq_zero (fun i hi => by
      rw [hK x hx i (Finset.mem_sdiff.mp hi).2, zero_mul, zero_smul]), zero_add]
  have hind := linearIndepOn_finset_iff.mp hli
  have hu : s.card + u.card = bilinearRank f := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
    have : s.card ≤ bilinearRank f := (Finset.card_le_univ s).trans (by simp)
    omega
  by_contra hlt
  have hle : u.card ≤ k := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := hk K (by omega)
  apply hxy
  have e1 := hind (fun i => a i x * b i x) (by
    show ∑ i ∈ s, (a i x * b i x) • c i = 0
    rw [← hsum x hx x, halt])
  have e3 := hind (fun i => a i x * b i y + a i y * b i x) (by
    show ∑ i ∈ s, (a i x * b i y + a i y * b i x) • c i = 0
    have h3 : f x y + f y x = 0 := by
      have := halt (x + y)
      simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at this
      rw [add_comm]; exact this
    rw [← h3, hsum x hx y, hsum y hy x, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [add_smul])
  rw [hsum x hx y]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h1 : a i x * b i x = 0 := e1 i hi
  have h3 : a i x * b i y + a i y * b i x = 0 := e3 i hi
  have : (a i x * b i y) * (a i x * b i y) = 0 := by
    linear_combination (a i x * b i y) * h3 - (a i y * b i y) * h1
  rw [mul_self_eq_zero.mp this, zero_smul]

end Alternating

section FreeNilpotent

variable (r : ℕ) (K : Type*) [Field K]

theorem br_coord (x y : FreeNilpotentLieAlgebras r 2 K) (o : Fin (hallList r 2).length) :
    (freeNilpotentLieBracket r 2 K x y) o =
      if r ≤ (o : ℕ) then co r K (pq r o).1 x * co r K (pq r o).2 y -
        co r K (pq r o).2 x * co r K (pq r o).1 y else 0 := by
  rw [freeNilpotentLieBracket, LinearMap.mul_apply', StructAlg.mul_apply]
  by_cases ho : r ≤ (o : ℕ)
  · obtain ⟨h1, h2, -⟩ := pq_spec ho o.isLt
    simp only [T_pair r K o ho, ho, ite_true]
    exact lhs_eval r K x y _ _ (by omega) (by omega)
  · simp only [T_leaf r K o (by omega), zero_mul, Finset.sum_const_zero, ho, ite_false]

theorem br_alt (x : FreeNilpotentLieAlgebras r 2 K) : freeNilpotentLieBracket r 2 K x x = 0 := by
  refine StructAlg.ext fun o => ?_
  rw [br_coord]
  split_ifs
  · rw [StructAlg.zero_apply]; ring
  · rfl

theorem pq_inj {o o' : Fin (hallList r 2).length} (ho : r ≤ (o : ℕ)) (ho' : r ≤ (o' : ℕ))
    (h : pq r o = pq r o') : o = o' := by
  obtain ⟨-, -, e⟩ := pq_spec ho o.isLt
  obtain ⟨-, -, e'⟩ := pq_spec ho' o'.isLt
  rw [h, ← e'] at e
  rw [List.getD_eq_getElem _ _ o.isLt, List.getD_eq_getElem _ _ o'.isLt] at e
  exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_hall r)).mp e)

theorem co_basis (p : ℕ) (i : Fin (hallList r 2).length) :
    co r K p (StructAlg.basis i : FreeNilpotentLieAlgebras r 2 K) = if (i : ℕ) = p then 1 else 0 := by
  by_cases hp : p < (hallList r 2).length
  · simp only [co, hp, dite_true, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    exact if_congr (by rw [Fin.ext_iff]) rfl rfl
  · have : ¬ (i : ℕ) = p := fun e => hp (e ▸ i.isLt)
    simp [co, hp, this]

/-- The bracket of the two letters of a basis bracket is that basis bracket. -/
theorem br_basis (o : Fin (hallList r 2).length) (ho : r ≤ (o : ℕ)) :
    freeNilpotentLieBracket r 2 K
      (StructAlg.basis ⟨(pq r o).1, by have := pq_spec ho o.isLt; omega⟩)
      (StructAlg.basis ⟨(pq r o).2, by have := pq_spec ho o.isLt; omega⟩) =
      (StructAlg.basis o : FreeNilpotentLieAlgebras r 2 K) := by
  obtain ⟨h1, h2, -⟩ := pq_spec ho o.isLt
  refine StructAlg.ext fun o' => ?_
  rw [br_coord]
  have hb : (StructAlg.basis o : FreeNilpotentLieAlgebras r 2 K) o' = if o' = o then 1 else 0 := by
    have := StructAlg.basis_repr (T := FreeNilpotentLieAlgebras.tensor r 2 K)
      (StructAlg.basis o) o'
    rw [Module.Basis.repr_self, Finsupp.single_apply] at this
    exact this.symm.trans (if_congr eq_comm rfl rfl)
  rw [hb]
  by_cases ho' : r ≤ (o' : ℕ) <;> by_cases he : o' = o <;> simp only [ho', he, ↓reduceIte]
  · subst he
    simp only [co_basis]
    simp [show ¬ (pq r o').1 = (pq r o').2 by omega]
    all_goals omega
  · obtain ⟨h1', h2', -⟩ := pq_spec ho' o'.isLt
    simp only [co_basis]
    have hne : ¬ ((pq r o').1 = (pq r o).1 ∧ (pq r o').2 = (pq r o).2) := fun ⟨e1, e2⟩ =>
      he (pq_inj r ho' ho (Prod.ext e1 e2))
    have hne2 : ¬ ((pq r o').2 = (pq r o).1 ∧ (pq r o').1 = (pq r o).2) := fun ⟨e1, e2⟩ => by omega
    by_cases a1 : (pq r o).1 = (pq r o').1 <;> by_cases a2 : (pq r o).2 = (pq r o').2 <;>
      by_cases a3 : (pq r o).1 = (pq r o').2 <;> by_cases a4 : (pq r o).2 = (pq r o').1 <;>
      simp_all
  · exact absurd (he ▸ ho) ho'

/-- The index of the basis bracket `[x_p, x_q]`. -/
theorem exists_pair_index (p q : ℕ) (hpq : p < q) (hq : q < r) :
    ∃ o : Fin (hallList r 2).length, r ≤ (o : ℕ) ∧ pq r o = (p, q) := by
  have hm : FreeNilpotentLieAlgebras.Tree.node (.leaf p) (.leaf q) ∈ hallList r 2 := by
    rw [hallList_two]
    exact List.mem_append_right _ (mem_pairs.mpr ⟨p, q, hpq, hq, rfl⟩)
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
  have hir : r ≤ i := by
    by_contra hlt
    have := getD_hall_lt (r := r) (i := i) (by omega)
    rw [List.getD_eq_getElem _ _ hi, he] at this
    cases this
  refine ⟨⟨i, hi⟩, hir, ?_⟩
  obtain ⟨-, -, e⟩ := pq_spec hir hi
  rw [List.getD_eq_getElem _ _ hi, he] at e
  simp only [FreeNilpotentLieAlgebras.Tree.node.injEq, FreeNilpotentLieAlgebras.Tree.leaf.injEq] at e
  exact Prod.ext e.1.symm e.2.symm

open Module in
theorem fn_lower (hr : 2 ≤ r) :
    (pairs r).length + (r - 2) + 1 ≤ bilinearRank (freeNilpotentLieBracket r 2 K) := by
  classical
  have hlen := length_hall r
  let b : Basis (Fin (hallList r 2).length) K (FreeNilpotentLieAlgebras r 2 K) := StructAlg.basis
  -- the brackets of the letters
  let oo : Fin (pairs r).length → Fin (hallList r 2).length := fun j => ⟨r + j, by omega⟩
  have hoo : ∀ j, r ≤ ((oo j : Fin _) : ℕ) := fun j => by simp [oo]
  let g : Fin (pairs r).length → FreeNilpotentLieAlgebras r 2 K × FreeNilpotentLieAlgebras r 2 K :=
    fun j => (StructAlg.basis ⟨(pq r (oo j)).1, by have := pq_spec (hoo j) (oo j).isLt; omega⟩,
      StructAlg.basis ⟨(pq r (oo j)).2, by have := pq_spec (hoo j) (oo j).isLt; omega⟩)
  have hg : LinearIndependent K (fun j => freeNilpotentLieBracket r 2 K (g j).1 (g j).2) := by
    have : (fun j => freeNilpotentLieBracket r 2 K (g j).1 (g j).2) = b ∘ oo := by
      funext j
      exact br_basis r K (oo j) (hoo j)
    rw [this]
    exact b.linearIndependent.comp oo (fun j j' e => by
      have := congrArg Fin.val e
      simp only [oo] at this
      exact Fin.ext (by omega))
  have h := alt_lower (freeNilpotentLieBracket r 2 K) (br_alt r K) g hg (r - 2) (by
    intro W hW
    let π : FreeNilpotentLieAlgebras r 2 K →ₗ[K] (Fin r → K) :=
      LinearMap.pi fun p : Fin r => b.coord ⟨p, by omega⟩
    have hπ : ∀ x : FreeNilpotentLieAlgebras r 2 K, ∀ p : Fin r, π x p = co r K p x := by
      intro x p
      simp [π, co_apply r K p (by omega), b, Module.Basis.coord_apply]
    have hfin : finrank K (FreeNilpotentLieAlgebras r 2 K) = (hallList r 2).length := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have hsurj : LinearMap.range π = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro v
      refine ⟨∑ p : Fin r, v p • b ⟨p, by omega⟩, funext fun p' => ?_⟩
      rw [hπ, map_sum]
      simp only [b, map_smul, co_basis, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single p' (fun p _ hp => by simp [Fin.val_ne_of_ne hp]) (by simp)]
      simp
    have hker : finrank K (LinearMap.ker π) = (hallList r 2).length - r := by
      have := LinearMap.finrank_range_add_finrank_ker π
      rw [hsurj, finrank_top, Module.finrank_fin_fun, hfin] at this
      omega
    let ψ := π.domRestrict W
    have h1 := LinearMap.finrank_range_add_finrank_ker ψ
    have h2 : finrank K (LinearMap.ker ψ) ≤ finrank K (LinearMap.ker π) := by
      rw [← Submodule.finrank_map_subtype_eq W (LinearMap.ker ψ)]
      apply Submodule.finrank_mono
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    have h3 : 2 ≤ finrank K (LinearMap.range ψ) := by omega
    let B := Module.finBasis K (LinearMap.range ψ)
    have i0 : 0 < finrank K (LinearMap.range ψ) := by omega
    obtain ⟨u, hu⟩ := (B ⟨0, i0⟩).2
    obtain ⟨v, hv⟩ := (B ⟨1, by omega⟩).2
    have hli : LinearIndependent K ![π u, π v] := by
      have hB := B.linearIndependent.comp ![(⟨0, i0⟩ : Fin _), ⟨1, by omega⟩] (by
        intro i j e
        fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff])
      have hB' := hB.map' (LinearMap.range ψ).subtype (Submodule.ker_subtype _)
      convert hB' using 1
      funext i
      fin_cases i
      · simp [← hu, ψ]
      · simp [← hv, ψ]
    refine ⟨u, u.2, v, v.2, fun hzero => ?_⟩
    -- some 2 × 2 minor of the letter coordinates is nonzero
    have hu0 : π u ≠ 0 := hli.ne_zero 0
    obtain ⟨p, hp⟩ : ∃ p, π u p ≠ 0 := by
      by_contra hc
      exact hu0 (funext fun p => by by_contra h'; exact hc ⟨p, h'⟩)
    have hminor : ∃ q, π u p * π v q - π u q * π v p ≠ 0 := by
      by_contra hc0
      have hc : ∀ q, π u p * π v q - π u q * π v p = 0 := fun q => by
        by_contra h'; exact hc0 ⟨q, h'⟩
      have hrel : (-(π v p)) • π u + (π u p) • π v = 0 := funext fun q => by
        have := hc q
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination this
      have := LinearIndependent.pair_iff.mp hli _ _ hrel
      exact hp this.2
    obtain ⟨q, hq⟩ := hminor
    have hpq : p ≠ q := fun e => by subst e; exact hq (by ring)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hlt
    · obtain ⟨o, ho, hop⟩ := exists_pair_index r p q hlt q.isLt
      have := congrArg (fun z : FreeNilpotentLieAlgebras r 2 K => z o) hzero
      simp only [br_coord, ho, ↓reduceIte, hop, StructAlg.zero_apply] at this
      rw [← hπ, ← hπ, ← hπ, ← hπ] at this
      exact hq this
    · obtain ⟨o, ho, hop⟩ := exists_pair_index r q p hlt p.isLt
      have := congrArg (fun z : FreeNilpotentLieAlgebras r 2 K => z o) hzero
      simp only [br_coord, ho, ↓reduceIte, hop, StructAlg.zero_apply] at this
      rw [← hπ, ← hπ, ← hπ, ← hπ] at this
      exact hq (by linear_combination -this))
  simpa using h

end FreeNilpotent

def Mf (i p q i' u v : ℕ) : ℤ :=
  (if p ≠ i ∧ i' = q ∧ u = min i p ∧ v = max i p then (if i < p then 1 else -1) else 0) -
    (if q ≠ i ∧ i' = p ∧ u = min i q ∧ v = max i q then (if i < q then 1 else -1) else 0)

theorem key_id (i p q i' u v : ℕ) (hpq : p < q) :
    (if p ≠ i then (if i < p then (1 : ℤ) else -1) * Mf q (min i p) (max i p) i' u v else 0) -
      (if q ≠ i then (if i < q then (1 : ℤ) else -1) * Mf p (min i q) (max i q) i' u v else 0) =
      Mf i p q i' u v + (if i = i' ∧ u = p ∧ v = q then 2 else 0) := by
  unfold Mf
  rcases lt_trichotomy i p with h1 | rfl | h1
  · have a1 : min i p = i := by omega
    have a2 : max i p = p := by omega
    have a3 : min i q = i := by omega
    have a4 : max i q = q := by omega
    have a5 : min q i = i := by omega
    have a6 : max q i = q := by omega
    have a7 : min p i = i := by omega
    have a8 : max p i = p := by omega
    have b1 : ¬ p < i := by omega
    have b2 : ¬ q < i := by omega
    have b3 : i < q := by omega
    have c1 : p ≠ i := by omega
    have c2 : q ≠ i := by omega
    have c3 : i ≠ p := by omega
    have c4 : i ≠ q := by omega
    have c5 : p ≠ q := by omega
    have c6 : q ≠ p := by omega
    simp only [a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, h1, c1, c2, c3, c4, c5, c6, ne_eq,
      not_false_eq_true, true_and, ↓reduceIte, one_mul]
    split_ifs <;> omega
  · have a3 : min i q = i := by omega
    have a4 : max i q = q := by omega
    have b3 : i < q := by omega
    have c2 : q ≠ i := by omega
    simp only [a3, a4, b3, c2, min_self, max_self, ne_eq, not_true_eq_false,
      false_and, not_false_eq_true, true_and, ↓reduceIte, one_mul]
    split_ifs <;> omega
  · rcases lt_trichotomy i q with h2 | rfl | h2
    · have a1 : min i p = p := by omega
      have a2 : max i p = i := by omega
      have a3 : min i q = i := by omega
      have a4 : max i q = q := by omega
      have a5 : min q p = p := by omega
      have a6 : max q p = q := by omega
      have a7 : min p i = p := by omega
      have a8 : max p i = i := by omega
      have a9 : min q i = i := by omega
      have a10 : max q i = q := by omega
      have a11 : min p q = p := by omega
      have a12 : max p q = q := by omega
      have b1 : ¬ i < p := by omega
      have b2 : ¬ q < i := by omega
      have b3 : ¬ q < p := by omega
      have c1 : p ≠ i := by omega
      have c2 : q ≠ i := by omega
      have c3 : i ≠ p := by omega
      have c4 : i ≠ q := by omega
      have c5 : p ≠ q := by omega
      have c6 : q ≠ p := by omega
      simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, b1, b2, b3, h1, h2, hpq,
        c1, c2, c3, c4, c5, c6, ne_eq, not_false_eq_true, true_and, ↓reduceIte, one_mul, neg_mul]
      split_ifs <;> omega
    · have a1 : min i p = p := by omega
      have a2 : max i p = i := by omega
      have b1 : ¬ i < p := by omega
      have c1 : p ≠ i := by omega
      simp only [a1, a2, b1, c1, min_self, max_self, ne_eq, not_true_eq_false,
        false_and, not_false_eq_true, true_and, ↓reduceIte, one_mul, neg_mul]
      split_ifs <;> omega
    · have a1 : min i p = p := by omega
      have a2 : max i p = i := by omega
      have a3 : min i q = q := by omega
      have a4 : max i q = i := by omega
      have a5 : min q p = p := by omega
      have a6 : max q p = q := by omega
      have a7 : min p q = p := by omega
      have a8 : max p q = q := by omega
      have b1 : ¬ i < p := by omega
      have b2 : ¬ i < q := by omega
      have b3 : ¬ q < p := by omega
      have c1 : p ≠ i := by omega
      have c2 : q ≠ i := by omega
      have c3 : i ≠ p := by omega
      have c4 : i ≠ q := by omega
      have c5 : p ≠ q := by omega
      have c6 : q ≠ p := by omega
      have a9 : min q i = q := by omega
      have a10 : max q i = i := by omega
      have a11 : min p i = p := by omega
      have a12 : max p i = i := by omega
      simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, b1, b2, b3, h1, h2, hpq, c1,
        c2, c3, c4, c5, c6, ne_eq, not_false_eq_true, true_and, ↓reduceIte, one_mul, neg_mul]
      split_ifs <;> omega


section KoszulPairs

open Catalogue FreeNilpotentLieAlgebras Module

variable (r : ℕ)

/-- The two letters of the basis bracket with index `r + t`. -/
def Pp (t : Fin (pairs r).length) : ℕ × ℕ := pq r (r + t)

theorem Pp_spec (t : Fin (pairs r).length) : (Pp r t).1 < (Pp r t).2 ∧ (Pp r t).2 < r := by
  have hlen := length_hall r
  obtain ⟨h1, h2, -⟩ := pq_spec (r := r) (k := r + t) (by omega) (by omega)
  exact ⟨h1, h2⟩

theorem Pp_inj {t t' : Fin (pairs r).length} (h : Pp r t = Pp r t') : t = t' := by
  have hlen := length_hall r
  have := pq_inj r (o := ⟨r + t, by omega⟩) (o' := ⟨r + t', by omega⟩) (by simp) (by simp) h
  have h2 := congrArg Fin.val this
  simp only at h2
  exact Fin.ext (by omega)

theorem exists_Pp (p q : ℕ) (hpq : p < q) (hq : q < r) : ∃ t, Pp r t = (p, q) := by
  obtain ⟨o, ho, hop⟩ := exists_pair_index r p q hpq hq
  have hlen := length_hall r
  refine ⟨⟨o - r, by have := o.isLt; omega⟩, ?_⟩
  simp only [Pp]
  rw [show r + (o - r) = (o : ℕ) by omega]
  exact hop

theorem ite_prod {K : Type*} [Field K] (A B : Prop) [Decidable A] [Decidable B] :
    (((if A ∧ B then (1 : ℤ) else 0 : ℤ)) : K) = (if A then (1 : K) else 0) * (if B then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

/-- The wedge tensor `(x_l, z_t, y_j) ↦ [x_l, y_j]_t` with integer entries. -/
def Wz : Tensor r (pairs r).length r ℤ := fun l t j =>
  (if (l : ℕ) = (Pp r t).1 ∧ (j : ℕ) = (Pp r t).2 then 1 else 0) -
    (if (l : ℕ) = (Pp r t).2 ∧ (j : ℕ) = (Pp r t).1 then 1 else 0)

theorem Wz_le (K : Type) [Field K] :
    borderRank (fun l t j => ((Wz r l t j : ℤ) : K)) ≤
      bilinearBorderRank (freeNilpotentLieBracket r 2 K) := by
  classical
  have hlen := length_hall r
  let b : Basis (Fin (hallList r 2).length) K (FreeNilpotentLieAlgebras r 2 K) := StructAlg.basis
  let T0 := bilinearTensor b b b (freeNilpotentLieBracket r 2 K)
  let S1 : Matrix (Fin r) (Fin (hallList r 2).length) K :=
    fun l x => if x = ⟨l, by omega⟩ then 1 else 0
  let S3 : Matrix (Fin (pairs r).length) (Fin (hallList r 2).length) K :=
    fun t x => if x = ⟨r + t, by omega⟩ then 1 else 0
  have hW : (fun l t j => ((Wz r l t j : ℤ) : K)) =
      (Tensor.mapThird S3 (Tensor.mapSecond S1 (Tensor.mapFirst S1 T0))).swap.cycle := by
    funext l t j
    simp only [Tensor.cycle, Tensor.swap, Tensor.mapThird, Tensor.mapSecond, Tensor.mapFirst, S1,
      S3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [T0, bilinearTensor, b, StructAlg.basis_repr]
    rw [br_coord]
    have hrt : r ≤ ((⟨r + t, by omega⟩ : Fin (hallList r 2).length) : ℕ) := by simp
    simp only [hrt, ite_true, co_basis]
    simp only [Wz, Pp, Int.cast_sub]
    exact congrArg₂ (· - ·) (ite_prod _ _) (ite_prod _ _)
  have h := ((((borderRankLE_borderRank T0).mapFirst S1).mapSecond S1).mapThird S3).swap.cycle
  rw [← hW] at h
  rw [bilinearBorderRank_eq b b b]
  exact borderRank_le_iff.mpr h

/-- The singleton `{i}`. -/
def sing (i : Fin r) : Set.powersetCard (Fin r) 1 := ⟨{i}, by simp⟩

/-- The pair of letters with index `t`. -/
def pset (t : Fin (pairs r).length) : Set.powersetCard (Fin r) (1 + 1) :=
  ⟨{⟨(Pp r t).1, by have := Pp_spec r t; omega⟩, ⟨(Pp r t).2, (Pp_spec r t).2⟩}, by
    show ({_, _} : Finset (Fin r)).card = 1 + 1
    rw [Finset.card_pair]
    intro h
    have := congrArg Fin.val h
    simp only at this
    have := (Pp_spec r t).1
    omega⟩

theorem insert_pair_iff (l i a b : Fin r) (hli : l ≠ i) (hab : (a : ℕ) < b) :
    (insert l {i} : Finset (Fin r)) = {a, b} ↔
      ((a : ℕ) = min (i : ℕ) (l : ℕ) ∧ (b : ℕ) = max (i : ℕ) (l : ℕ)) := by
  have hli' : (l : ℕ) ≠ i := fun e => hli (Fin.ext e)
  constructor
  · intro h
    have h1 := (Finset.ext_iff.mp h l).mp (by simp)
    have h2 := (Finset.ext_iff.mp h i).mp (by simp)
    have h3 := (Finset.ext_iff.mp h a).mpr (by simp)
    have h4 := (Finset.ext_iff.mp h b).mpr (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2 h3 h4
    omega
  · intro h
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega

theorem ks_lemma (l i : Fin r) (t' : Fin (pairs r).length) :
    koszulSlices 1 l (sing r i) (pset r t') =
      if (l : ℕ) ≠ i ∧ (Pp r t').1 = min (i : ℕ) l ∧ (Pp r t').2 = max (i : ℕ) l then
        (if (i : ℕ) < l then 1 else -1) else 0 := by
  have hs' := Pp_spec r t'
  unfold koszulSlices sing pset
  simp only [Finset.mem_singleton, Finset.prod_singleton]
  by_cases hl : l = i
  · subst hl
    simp
  · have hl' : (l : ℕ) ≠ i := fun e => hl (Fin.ext e)
    simp only [insert_pair_iff r l i ⟨(Pp r t').1, by omega⟩ ⟨(Pp r t').2, hs'.2⟩ hl hs'.1, hl,
      not_false_eq_true,
      true_and, hl', ne_eq, Fin.lt_def]

/-- The entries of the degree-one Koszul flattening of the wedge tensor. -/
theorem kz_entry (i i' : Fin r) (t t' : Fin (pairs r).length) :
    (NaturalFlattening.koszulDegreeFirst.{0} 1).intMatrix (Wz r) (sing r i, t) (pset r t', i') =
      Mf i (Pp r t).1 (Pp r t).2 i' (Pp r t').1 (Pp r t').2 := by
  classical
  have hs := Pp_spec r t
  rw [NaturalFlattening.intMatrix_eq]
  simp only [NaturalFlattening.koszulDegreeFirst, NaturalFlattening.ofSlices,
    Tensor.sliceFlattening, Tensor.sliceMatrix, Matrix.map_apply, Int.coe_castRingHom, Int.cast_id,
    ks_lemma, Wz, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  have e1 : ∀ (c : ℕ) (hc : c < r) (P : Prop) [Decidable P] (g : Fin r → ℤ),
      (∑ l : Fin r, if (l : ℕ) = c ∧ P then g l else 0) = if P then g ⟨c, hc⟩ else 0 := by
    intro c hc P _ g
    rw [Finset.sum_eq_single ⟨c, hc⟩ (fun l _ hl => by
      have : ¬ ((l : ℕ) = c ∧ P) := fun h => hl (Fin.ext h.1)
      simp only [this, ↓reduceIte]) (by simp)]
    simp only [true_and]
  rw [e1 _ (by omega), e1 _ (by omega)]
  unfold Mf
  congr 1
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all

/-- The Koszul flattening of the wedge tensor on rows `({i}, t)` and columns `(pair t', i')`. -/
def Mz (x y : Fin r × Fin (pairs r).length) : ℤ :=
  Mf x.1 (Pp r x.2).1 (Pp r x.2).2 y.1 (Pp r y.2).1 (Pp r y.2).2

theorem sum_single (P : Prop) [Decidable P] (c : ℕ) (hc : c < r) (a b : ℕ)
    (t0 : Fin (pairs r).length) (ht0 : P → Pp r t0 = (a, b)) (s : ℤ)
    (F : Fin r × Fin (pairs r).length → ℤ) :
    (∑ z : Fin r × Fin (pairs r).length,
      (if P ∧ (z.1 : ℕ) = c ∧ (Pp r z.2).1 = a ∧ (Pp r z.2).2 = b then s else 0) * F z) =
      if P then s * F (⟨c, hc⟩, t0) else 0 := by
  classical
  by_cases hP : P
  · rw [Finset.sum_eq_single (⟨c, hc⟩, t0)]
    · have h0 := ht0 hP
      simp [hP, h0]
    · intro z _ hz
      have : ¬ (P ∧ (z.1 : ℕ) = c ∧ (Pp r z.2).1 = a ∧ (Pp r z.2).2 = b) := fun h => hz
        (Prod.ext (Fin.ext h.2.1) (Pp_inj r (by rw [ht0 hP]; exact Prod.ext h.2.2.1 h.2.2.2)))
      simp only [this, ↓reduceIte, zero_mul]
    · simp
  · simp [hP]

theorem Mz_sq (x y : Fin r × Fin (pairs r).length) :
    ∑ z, Mz r x z * Mz r z y = Mz r x y + if x = y then 2 else 0 := by
  classical
  obtain ⟨i, t⟩ := x
  obtain ⟨i', t'⟩ := y
  have hs := Pp_spec r t
  have hexp : ∀ z, Mz r (i, t) z =
      (if (Pp r t).1 ≠ (i : ℕ) ∧ (z.1 : ℕ) = (Pp r t).2 ∧ (Pp r z.2).1 = min (i : ℕ) (Pp r t).1 ∧
        (Pp r z.2).2 = max (i : ℕ) (Pp r t).1 then (if (i : ℕ) < (Pp r t).1 then 1 else -1) else 0) -
      (if (Pp r t).2 ≠ (i : ℕ) ∧ (z.1 : ℕ) = (Pp r t).1 ∧ (Pp r z.2).1 = min (i : ℕ) (Pp r t).2 ∧
        (Pp r z.2).2 = max (i : ℕ) (Pp r t).2 then (if (i : ℕ) < (Pp r t).2 then 1 else -1) else 0) :=
    fun z => rfl
  rw [Finset.sum_congr rfl (fun z _ => by rw [hexp z])]
  simp only [sub_mul, Finset.sum_sub_distrib]
  obtain ⟨t1, ht1⟩ : ∃ t1, (Pp r t).1 ≠ i →
      Pp r t1 = (min (i : ℕ) (Pp r t).1, max (i : ℕ) (Pp r t).1) := by
    by_cases h : (Pp r t).1 = (i : ℕ)
    · exact ⟨t, fun h' => absurd h h'⟩
    · obtain ⟨t1, ht1⟩ := exists_Pp r (min (i : ℕ) (Pp r t).1) (max (i : ℕ) (Pp r t).1)
        (by omega) (by have := i.isLt; omega)
      exact ⟨t1, fun _ => ht1⟩
  obtain ⟨t2, ht2⟩ : ∃ t2, (Pp r t).2 ≠ i →
      Pp r t2 = (min (i : ℕ) (Pp r t).2, max (i : ℕ) (Pp r t).2) := by
    by_cases h : (Pp r t).2 = (i : ℕ)
    · exact ⟨t, fun h' => absurd h h'⟩
    · obtain ⟨t2, ht2⟩ := exists_Pp r (min (i : ℕ) (Pp r t).2) (max (i : ℕ) (Pp r t).2)
        (by omega) (by have := i.isLt; omega)
      exact ⟨t2, fun _ => ht2⟩
  rw [sum_single r _ (Pp r t).2 hs.2 _ _ t1 ht1, sum_single r _ (Pp r t).1 (by omega) _ _ t2 ht2]
  have key := key_id i (Pp r t).1 (Pp r t).2 i' (Pp r t').1 (Pp r t').2 hs.1
  have hxy : ((i, t) = (i', t')) ↔
      ((i : ℕ) = i' ∧ (Pp r t').1 = (Pp r t).1 ∧ (Pp r t').2 = (Pp r t).2) := by
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h1, h2, h3⟩
      exact Prod.ext (Fin.ext h1) (Pp_inj r (Prod.ext h2.symm h3.symm))
  rw [if_congr hxy rfl rfl]
  have m0 : Mz r (i, t) (i', t') =
      Mf i (Pp r t).1 (Pp r t).2 i' (Pp r t').1 (Pp r t').2 := rfl
  rw [m0]
  by_cases h1 : (Pp r t).1 = (i : ℕ)
  · have h2 : (Pp r t).2 ≠ (i : ℕ) := by omega
    have m2 : Mz r (⟨(Pp r t).1, by omega⟩, t2) (i', t') =
        Mf (Pp r t).1 (min (i : ℕ) (Pp r t).2) (max (i : ℕ) (Pp r t).2) i' (Pp r t').1
          (Pp r t').2 := by
      simp only [Mz, ht2 h2]
    rw [m2]
    have n1 : ¬ ((Pp r t).1 ≠ (i : ℕ)) := not_not.mpr h1
    simp only [n1, ↓reduceIte] at key ⊢
    linarith
  · by_cases h2 : (Pp r t).2 = (i : ℕ)
    · have m1 : Mz r (⟨(Pp r t).2, hs.2⟩, t1) (i', t') =
          Mf (Pp r t).2 (min (i : ℕ) (Pp r t).1) (max (i : ℕ) (Pp r t).1) i' (Pp r t').1
            (Pp r t').2 := by
        simp only [Mz, ht1 h1]
      rw [m1]
      have n2 : ¬ ((Pp r t).2 ≠ (i : ℕ)) := not_not.mpr h2
      simp only [n2, h1, ↓reduceIte, not_false_eq_true, ne_eq] at key ⊢
      linarith
    · have m1 : Mz r (⟨(Pp r t).2, hs.2⟩, t1) (i', t') =
          Mf (Pp r t).2 (min (i : ℕ) (Pp r t).1) (max (i : ℕ) (Pp r t).1) i' (Pp r t').1
            (Pp r t').2 := by
        simp only [Mz, ht1 h1]
      have m2 : Mz r (⟨(Pp r t).1, by omega⟩, t2) (i', t') =
          Mf (Pp r t).1 (min (i : ℕ) (Pp r t).2) (max (i : ℕ) (Pp r t).2) i' (Pp r t').1
            (Pp r t').2 := by
        simp only [Mz, ht2 h2]
      rw [m1, m2]
      simp only [h1, h2, ↓reduceIte, not_false_eq_true, ne_eq] at key ⊢
      linarith

/-- The degree-one Koszul flattening certificate: `r · r(r-1)/2 ≤ (r - 1) · borderRank`. -/
theorem fn_border (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    r * (pairs r).length ≤ (r - 1) * bilinearBorderRank (freeNilpotentLieBracket r 2 K) := by
  classical
  let e : Fin (r * (pairs r).length) ≃ Fin r × Fin (pairs r).length := finProdFinEquiv.symm
  let rows : Fin (r * (pairs r).length) → Set.powersetCard (Fin r) 1 × Fin (pairs r).length :=
    fun a => (sing r (e a).1, (e a).2)
  let cols : Fin (r * (pairs r).length) → Set.powersetCard (Fin r) (1 + 1) × Fin r :=
    fun a => (pset r (e a).2, (e a).1)
  let B : Matrix (Fin (r * (pairs r).length)) (Fin (r * (pairs r).length)) ℤ :=
    fun a b => Mz r (e a) (e b) - if a = b then 1 else 0
  have hB : ((NaturalFlattening.koszulDegreeFirst.{0} 1).intMatrix (Wz r)).submatrix rows cols * B =
      (2 : ℤ) • 1 := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, rows, cols, kz_entry, B, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hsum : ∑ c, Mf (e a).1 (Pp r (e a).2).1 (Pp r (e a).2).2 (e c).1 (Pp r (e c).2).1
        (Pp r (e c).2).2 * Mz r (e c) (e b) = ∑ z, Mz r (e a) z * Mz r z (e b) :=
      Equiv.sum_comp e (fun z => Mz r (e a) z * Mz r z (e b))
    rw [hsum, Mz_sq]
    simp only [Mz, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, e.injective.eq_iff]
    split_ifs <;> ring
  have hb := (NaturalFlattening.koszulDegreeFirst.{0} 1).le_borderRank_of_int_mul_eq_smul_one
    (F := K) (Wz r) rows cols B hB (by exact_mod_cast h2)
  rw [Nat.choose_one_right] at hb
  exact hb.trans (Nat.mul_le_mul_left _ (Wz_le r K))

end KoszulPairs

theorem main (r : ℕ) (h_r : 2 ≤ r) :
    ((⌈(((r : ℚ) ^ 2) / (2 : ℚ))⌉ : ℤ) : ℚ) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.freeNilpotentLieBracket r 2 ℂ) : ℕ) : ℚ) := by
  have hb := fn_border r ℂ two_ne_zero
  generalize OpenTanuki.bilinearBorderRank (Catalogue.freeNilpotentLieBracket r 2 ℂ) = B at hb ⊢
  have hq : ((r * (pairs r).length : ℕ) : ℚ) ≤ (((r - 1) * B : ℕ) : ℚ) := by exact_mod_cast hb
  push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at hq
  rw [cast_pairs r (by omega)] at hq
  have hr1 : (0 : ℚ) < (r : ℚ) - 1 := by
    have : (2 : ℚ) ≤ r := by exact_mod_cast h_r
    linarith
  have key : (r : ℚ) ^ 2 / 2 ≤ B := by
    have h3 : ((r : ℚ) - 1) * ((r : ℚ) ^ 2 / 2) ≤ ((r : ℚ) - 1) * B := by nlinarith
    exact le_of_mul_le_mul_left h3 hr1
  have hc : ⌈(r : ℚ) ^ 2 / 2⌉ ≤ (B : ℤ) := Int.ceil_le.mpr (by exact_mod_cast key)
  exact_mod_cast hc

end FreeNilpotentLieAlgebras.R004412