import Catalogue.WreathRookMonoidAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Catalogue.CyclicGroups
import OpenTanuki.Bilinear.NaiveBounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Group.TypeTags.Finite
import OpenTanuki.Algebra.QuadraticGroupAlgebra
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace WreathRookMonoidAlgebras.R022910
open OpenTanuki Catalogue

section Count

variable {G : Type*}

/-- The words whose nonzero first components are distinct and avoid the set `S`. -/
def Avoid (S : Finset ℕ) (w : List (ℕ × G)) : Bool :=
  decide (((w.map Prod.fst).filter (· ≠ 0)).Nodup ∧ ∀ p ∈ w, p.1 ∉ S)

theorem avoid_cons_zero {S : Finset ℕ} (h0 : 0 ∉ S) (w : List (ℕ × G)) {a : ℕ × G}
    (ha : a.1 = 0) : Avoid S (a :: w) = Avoid S w := by
  unfold Avoid
  apply decide_eq_decide.mpr
  simp only [List.map_cons, ha, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
    Bool.false_eq_true, ↓reduceIte, List.forall_mem_cons]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h0, h.2⟩⟩

theorem avoid_cons_ne (S : Finset ℕ) (w : List (ℕ × G)) {a : ℕ × G} (ha : a.1 ≠ 0) :
    Avoid S (a :: w) = (decide (a.1 ∉ S) && Avoid (insert a.1 S) w) := by
  unfold Avoid
  rw [← Bool.decide_and]
  apply decide_eq_decide.mpr
  simp only [List.map_cons, List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true,
    ↓reduceIte, List.nodup_cons, List.mem_filter, List.mem_map,
    List.forall_mem_cons, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h3, h2, fun p hp => ⟨fun he => h1 ⟨⟨p, hp, he⟩, trivial⟩, h4 p hp⟩⟩
  · rintro ⟨h3, h2, h4⟩
    exact ⟨⟨fun ⟨⟨p, hp, he⟩, _⟩ => (h4 p hp).1 he, h2⟩, h3, fun p hp => (h4 p hp).2⟩

/-- The closed form `∑_j C(k, j) N(N - 1)⋯(N - j + 1) m^j`. -/
def cf (m k N : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), k.choose j * N.descFactorial j * m ^ j

theorem cf_zero (m N : ℕ) : cf m 0 N = 1 := by
  simp [cf]

theorem cf_succ (m k N : ℕ) : cf m (k + 1) N = cf m k N + N * m * cf m k (N - 1) := by
  unfold cf
  rw [Finset.sum_range_succ' _ (k + 1)]
  simp only [Nat.choose_succ_succ', add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range (k + 1), k.choose (j + 1) * N.descFactorial (j + 1) * m ^ (j + 1) +
      (k + 1).choose 0 * N.descFactorial 0 * m ^ 0 =
      ∑ j ∈ Finset.range (k + 1), k.choose j * N.descFactorial j * m ^ j := by
    rw [show (k + 1).choose 0 = k.choose 0 by simp,
      ← Finset.sum_range_succ' (fun j => k.choose j * N.descFactorial j * m ^ j) (k + 1),
      Finset.sum_range_succ, Nat.choose_succ_self, zero_mul, zero_mul, add_zero]
  have h2 : ∑ j ∈ Finset.range (k + 1), k.choose j * N.descFactorial (j + 1) * m ^ (j + 1) =
      N * m * ∑ j ∈ Finset.range (k + 1), k.choose j * (N - 1).descFactorial j * m ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases N with _ | N
    · simp
    · rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel, pow_succ]
      ring
  omega

/-- The number of words of length `k` over the letters `L` whose nonzero first components are
distinct and avoid `S`. -/
def cnt (L : List (ℕ × G)) (k : ℕ) (S : Finset ℕ) : ℕ :=
  (words L k).countP (Avoid S)

theorem sum_flatMap_nat {α β : Type*} (l : List α) (g : α → List β) (h : β → ℕ) :
    ((l.flatMap g).map h).sum = (l.map fun a => ((g a).map h).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem nodup_pid (n : ℕ) : (pid n).Nodup :=
  List.Nodup.map (fun a b h => by omega) List.nodup_range

theorem length_pid (n : ℕ) : (pid n).length = n := by
  simp [pid]

theorem countP_pid_not_mem (n : ℕ) {S : Finset ℕ} (hS : S ⊆ (pid n).toFinset) :
    (pid n).countP (fun v => decide (v ∉ S)) = n - S.card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_pid n).filter _),
    List.toFinset_filter]
  have : ((pid n).toFinset.filter fun v => decide (v ∉ S) = true) = (pid n).toFinset \ S := by
    ext v
    simp [Finset.mem_sdiff]
  rw [this, Finset.card_sdiff_of_subset hS, List.toFinset_card_of_nodup (nodup_pid n),
    length_pid]

theorem zero_not_mem_pid (n : ℕ) : 0 ∉ pid n := fun h => pid_ne_zero h rfl

theorem countP_words_succ {α : Type*} (L : List α) (k : ℕ) (p : List α → Bool) :
    (words L (k + 1)).countP p = (L.map fun a => (words L k).countP fun w => p (a :: w)).sum := by
  rw [words, List.countP_flatMap]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, List.countP_map]
  rfl

theorem sum_map_ite (S : Finset ℕ) (m c : ℕ) (l : List ℕ) :
    (l.map fun v => m * if v ∈ S then 0 else c).sum = m * c * l.countP (fun v => decide (v ∉ S)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases ha : a ∈ S
    · simp [ha]
    · simp [ha]; ring

theorem cnt_eq [Group G] (n : ℕ) {m : ℕ} (eG : Fin m ≃ G) (k : ℕ) :
    ∀ S : Finset ℕ, S ⊆ (pid n).toFinset →
      cnt (WreathRookMonoidAlgebras.letters n eG) k S = cf m k (n - S.card) := by
  induction k with
  | zero =>
    intro S _
    simp [cnt, words, Avoid, cf_zero]
  | succ k ih =>
    intro S hS
    have h0 : 0 ∉ S := fun h => zero_not_mem_pid n (List.mem_toFinset.mp (hS h))
    rw [cf_succ]
    unfold cnt at ih ⊢
    rw [countP_words_succ]
    generalize words (WreathRookMonoidAlgebras.letters n eG) k = W at ih ⊢
    simp only [WreathRookMonoidAlgebras.letters, List.map_cons, List.sum_cons, sum_flatMap_nat,
      List.map_map]
    have hhead : W.countP (fun w => Avoid S ((0, (1 : G)) :: w)) = W.countP (Avoid S) := by
      congr 1
      funext w
      exact avoid_cons_zero h0 w rfl
    rw [hhead, ih S hS]
    have htail : ∀ v ∈ pid n, (((List.finRange m).map ((fun a => W.countP fun w => Avoid S (a :: w)) ∘
        fun i => (v, eG i))).sum) = m * if v ∈ S then 0 else cf m k (n - S.card - 1) := by
      intro v hv
      have hv0 : v ≠ 0 := fun h => pid_ne_zero hv h
      have hc : ∀ i, W.countP (fun w => Avoid S ((v, eG i) :: w)) =
          if v ∈ S then 0 else cf m k (n - S.card - 1) := by
        intro i
        have : (fun w => Avoid S ((v, eG i) :: w)) = fun w => (decide (v ∉ S) && Avoid (insert v S) w) :=
          funext fun w => avoid_cons_ne S w (a := (v, eG i)) hv0
        rw [this]
        by_cases hvS : v ∈ S
        · simp [hvS]
        · have hsub : insert v S ⊆ (pid n).toFinset :=
            Finset.insert_subset (List.mem_toFinset.mpr hv) hS
          simp only [hvS, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
          rw [ih (insert v S) hsub, Finset.card_insert_of_notMem hvS, Nat.sub_sub]
      simp only [Function.comp_def, hc, List.map_const', List.sum_replicate, List.length_finRange,
        smul_eq_mul]
    rw [List.map_congr_left htail, sum_map_ite, countP_pid_not_mem n hS]
    ring

/-- The number of elements of `G ≀ R_n` for a group with `m` elements, the length of the list of
its words. -/
theorem length_elems [Group G] [DecidableEq G] (n : ℕ) {m : ℕ} (eG : Fin m ≃ G) :
    (WreathRookMonoidAlgebras.monoid n eG).elems.length = cf m n n := by
  have h := cnt_eq n eG n ∅ (Finset.empty_subset _)
  simp only [Finset.card_empty, Nat.sub_zero] at h
  rw [← h]
  unfold cnt
  rw [List.countP_eq_length_filter]
  change ((words _ n).filter WreathRookMonoidAlgebras.IsInjective).length = _
  congr 2
  funext w
  simp [Avoid, WreathRookMonoidAlgebras.IsInjective]

/-- The closed form in rational numbers: `∑_k C(n, k)^2 k! m^k`. -/
theorem cf_cast (m n : ℕ) : (cf m n n : ℚ) = ∑ k ∈ Finset.Icc 0 n,
    ((((Nat.factorial n : ℕ) : ℚ) / (((Nat.factorial k : ℕ) : ℚ) *
      ((Nat.factorial (n - k) : ℕ) : ℚ))) ^ 2 * ((Nat.factorial k : ℕ) : ℚ)) * (m : ℚ) ^ k := by
  unfold cf
  rw [Nat.range_succ_eq_Icc_zero]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := (Finset.mem_Icc.mp hk).2
  rw [← Nat.cast_choose ℚ hk', Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

end Count

section Words

variable {G : Type*} [Group G]

/-- The partial identity of `{1, …, n}` defined everywhere except at `i`, as a word. -/
def pw (n i : ℕ) : List (ℕ × G) := (pid n).map fun v => if v = i then (0, 1) else (v, 1)

theorem length_pw (n i : ℕ) : (pw (G := G) n i).length = n := by
  simp [pw, pid]

theorem mem_pid_iff {n v : ℕ} : v ∈ pid n ↔ 1 ≤ v ∧ v ≤ n := by
  simp only [pid, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨v - 1, by omega, by omega⟩

theorem getD_pid {n j : ℕ} (hj : j < n) : (pid n).getD j 0 = j + 1 := by
  simp [pid, List.getD_eq_getElem?_getD, hj]

theorem getD_pw {n j : ℕ} (i : ℕ) (hj : j < n) :
    (pw (G := G) n i).getD j (0, 1) = if j + 1 = i then (0, 1) else (j + 1, 1) := by
  simp [pw, pid, List.getD_eq_getElem?_getD, hj]

theorem pw_mem [DecidableEq G] (n : ℕ) {m : ℕ} (eG : Fin m ≃ G) (i : ℕ) :
    pw n i ∈ (WreathRookMonoidAlgebras.monoid n eG).elems := by
  refine List.mem_filter.mpr ⟨mem_words.mpr ⟨length_pw n i, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    split_ifs
    · exact WreathRookMonoidAlgebras.mem_letters.mpr (Or.inl rfl)
    · exact WreathRookMonoidAlgebras.mem_letters.mpr (Or.inr hv)
  · simp only [WreathRookMonoidAlgebras.IsInjective, decide_eq_true_eq, pw, List.map_map,
      List.filter_map]
    have hn : ((pid n).filter ((fun v => decide (v ≠ 0)) ∘ Prod.fst ∘
        fun v => if v = i then ((0 : ℕ), (1 : G)) else (v, 1))).Nodup :=
      (nodup_pid_aux n).filter _
    refine (List.Nodup.map_on (fun x hx y hy hxy => ?_) hn)
    simp only [List.mem_filter, Function.comp_apply] at hx hy
    split_ifs at hxy hx hy <;> simp_all
where
  nodup_pid_aux (n : ℕ) : (pid n).Nodup :=
    List.Nodup.map (fun a b h => by omega) List.nodup_range

/-- An entry of an element whose first component is `0` is the undefined letter. -/
theorem getD_eq_of_fst [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {a : List (ℕ × G)}
    (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) (j : ℕ)
    (h0 : (a.getD j (0, 1)).1 = 0) : a.getD j (0, 1) = (0, 1) := by
  rw [List.getD_eq_getElem?_getD] at h0 ⊢
  cases hj : a[j]? with
  | none => rfl
  | some q =>
    rw [hj] at h0
    have hq : q ∈ a := List.mem_of_getElem? hj
    have hl := (mem_words.mp (List.mem_filter.mp ha).1).2 q hq
    exact WreathRookMonoidAlgebras.eq_of_mem_letters hl h0

/-- The entries of an element are letters: `(0, 1)` or a pair with first component in `pid n`. -/
theorem fst_mem_of_mem [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {a : List (ℕ × G)}
    (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) {q : ℕ × G} (hq : q ∈ a) :
    q = (0, 1) ∨ q.1 ∈ pid n :=
  WreathRookMonoidAlgebras.mem_letters.mp ((mem_words.mp (List.mem_filter.mp ha).1).2 q hq)

theorem length_of_mem [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {a : List (ℕ × G)}
    (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) : a.length = n :=
  (mem_words.mp (List.mem_filter.mp ha).1).1

/-- Left multiplication by `pw n i` removes the value `i`. -/
theorem act_pw {n i : ℕ} {q : ℕ × G} (hq : q = (0, 1) ∨ q.1 ∈ pid n) :
    WreathRookMonoidAlgebras.act (pw n i) q = if q.1 = i then (0, 1) else q := by
  rcases hq with rfl | hq
  · simp [WreathRookMonoidAlgebras.act]
  · have h0 : q.1 ≠ 0 := pid_ne_zero hq
    have hlt : q.1 - 1 < n := by have := mem_pid_iff.mp hq; omega
    rw [WreathRookMonoidAlgebras.act_of_ne _ h0, getD_pw i hlt, Nat.sub_add_cancel (by omega)]
    by_cases hi : q.1 = i
    · simp [hi]
    · simp [hi, h0]

theorem mul_pw_left [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {a : List (ℕ × G)}
    (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) (i : ℕ) :
    WreathRookMonoidAlgebras.mul (pw n i) a = a.map fun q => if q.1 = i then (0, 1) else q :=
  List.map_congr_left fun _ hq => act_pw (fst_mem_of_mem ha hq)

theorem mul_pw_right [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {a : List (ℕ × G)}
    (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) (i j : ℕ) (hj : j < n) :
    (WreathRookMonoidAlgebras.mul a (pw n i)).getD j (0, 1) =
      if j + 1 = i then (0, 1) else a.getD j (0, 1) := by
  rw [WreathRookMonoidAlgebras.mul, WreathRookMonoidAlgebras.getD_map_act, getD_pw i hj]
  split_ifs
  · exact WreathRookMonoidAlgebras.act_zero a
  · rw [WreathRookMonoidAlgebras.act_of_ne _ (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    split_ifs with h0
    · exact (getD_eq_of_fst ha j h0).symm
    · simp

theorem pw_mul_pw (n i k : ℕ) :
    WreathRookMonoidAlgebras.mul (pw (G := G) n i) (pw n k) =
      (pid n).map fun v => if v = i ∨ v = k then ((0 : ℕ), (1 : G)) else (v, 1) := by
  rw [WreathRookMonoidAlgebras.mul]
  conv_lhs => arg 2; rw [pw]
  rw [List.map_map]
  refine List.map_congr_left fun v hv => ?_
  simp only [Function.comp_apply]
  rw [act_pw (by split_ifs <;> simp [hv])]
  by_cases hk : v = k
  · simp [hk]
  · by_cases hi : v = i
    · subst hi
      simp [hk]
    · simp [hi, hk]

theorem pw_comm (n i k : ℕ) :
    WreathRookMonoidAlgebras.mul (pw (G := G) n i) (pw n k) =
      WreathRookMonoidAlgebras.mul (pw n k) (pw n i) := by
  rw [pw_mul_pw, pw_mul_pw]
  exact List.map_congr_left fun v _ => by simp only [or_comm]

theorem pw_idem (n i : ℕ) :
    WreathRookMonoidAlgebras.mul (pw (G := G) n i) (pw n i) = pw n i := by
  rw [pw_mul_pw]
  simp [pw]

end Words

section Ranks

variable {G : Type*} [Group G]

theorem getD_of_lt {α : Type*} (l : List α) (d : α) {j : ℕ} (h : j < l.length) :
    l.getD j d = l[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The domain of a word as a set of points of `{1, …, n}`: the `v` whose entry at position
`v - 1` is defined. -/
def dmn (n : ℕ) (a : List (ℕ × G)) : Finset ℕ :=
  (pid n).toFinset.filter fun v => (a.getD (v - 1) (0, 1)).1 ≠ 0

/-- The image of a word: its nonzero first components. -/
def rng (a : List (ℕ × G)) : Finset ℕ :=
  ((a.map Prod.fst).filter (· ≠ 0)).toFinset

/-- The rank of a word, the size of its domain. -/
def rk (n : ℕ) (a : List (ℕ × G)) : ℕ := (dmn n a).card

theorem dmn_subset (n : ℕ) (a : List (ℕ × G)) : dmn n a ⊆ (pid n).toFinset :=
  Finset.filter_subset _ _

theorem rng_subset [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {a : List (ℕ × G)}
    (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) : rng a ⊆ (pid n).toFinset := by
  intro v hv
  simp only [rng, List.mem_toFinset, List.mem_filter, List.mem_map, ne_eq,
    decide_eq_true_eq] at hv
  obtain ⟨⟨q, hq, rfl⟩, h0⟩ := hv
  rcases fst_mem_of_mem ha hq with h | h
  · simp [h] at h0
  · exact List.mem_toFinset.mpr h

omit [Group G] in
theorem mem_rng {a : List (ℕ × G)} {i : ℕ} (hi : i ≠ 0) : i ∈ rng a ↔ ∃ q ∈ a, q.1 = i := by
  simp only [rng, List.mem_toFinset, List.mem_filter, List.mem_map, ne_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · intro h
    exact ⟨h, hi⟩

theorem dmn_mul_pw [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {a : List (ℕ × G)}
    (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) (i : ℕ) :
    dmn n (WreathRookMonoidAlgebras.mul a (pw n i)) = (dmn n a).erase i := by
  ext v
  simp only [dmn, Finset.mem_filter, Finset.mem_erase, List.mem_toFinset]
  by_cases hv : v ∈ pid n
  · have hv' := mem_pid_iff.mp hv
    have hlt : v - 1 < n := by omega
    rw [mul_pw_right ha i _ hlt, Nat.sub_add_cancel hv'.1]
    by_cases hvi : v = i
    · subst hvi
      simp
    · simp [hvi, hv]
  · simp [hv]

theorem mul_pw_eq [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {a : List (ℕ × G)}
    (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) {i : ℕ} (hi : i ∉ dmn n a) :
    WreathRookMonoidAlgebras.mul a (pw n i) = a := by
  have hl : (WreathRookMonoidAlgebras.mul a (pw n i)).length = n := by
    simp [WreathRookMonoidAlgebras.mul, length_pw]
  apply List.ext_getElem (by rw [hl, length_of_mem ha])
  intro j h1 h2
  rw [hl] at h1
  rw [← getD_of_lt _ (0, 1), ← getD_of_lt _ (0, 1), mul_pw_right ha i j h1]
  split_ifs with hj
  · subst hj
    have hv : j + 1 ∈ (pid n).toFinset := List.mem_toFinset.mpr (mem_pid_iff.mpr (by omega))
    have h0 : (a.getD j (0, 1)).1 = 0 := by
      by_contra h0
      exact hi (Finset.mem_filter.mpr ⟨hv, by rwa [Nat.add_sub_cancel]⟩)
    exact (getD_eq_of_fst ha _ h0).symm
  · rfl

theorem rk_mul_pw_le [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {a : List (ℕ × G)}
    (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) (i : ℕ) :
    rk n (WreathRookMonoidAlgebras.mul a (pw n i)) ≤ rk n a := by
  rw [rk, rk, dmn_mul_pw ha]
  exact Finset.card_erase_le

theorem rk_mul_pw_lt [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {a : List (ℕ × G)}
    (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) {i : ℕ} (hi : i ∈ dmn n a) :
    rk n (WreathRookMonoidAlgebras.mul a (pw n i)) < rk n a := by
  rw [rk, rk, dmn_mul_pw ha]
  exact Finset.card_erase_lt_of_mem hi

theorem getD_map_kill (a : List (ℕ × G)) (i j : ℕ) :
    (a.map fun q => if q.1 = i then ((0 : ℕ), (1 : G)) else q).getD j (0, 1) =
      if (a.getD j (0, 1)).1 = i then (0, 1) else a.getD j (0, 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases a[j]? <;> simp

theorem dmn_pw_mul [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {a : List (ℕ × G)}
    (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) (i : ℕ) :
    dmn n (WreathRookMonoidAlgebras.mul (pw n i) a) =
      (dmn n a).filter fun v => (a.getD (v - 1) (0, 1)).1 ≠ i := by
  ext v
  simp only [dmn, Finset.mem_filter, mul_pw_left ha, getD_map_kill]
  split_ifs with h
  · constructor
    · rintro ⟨-, h'⟩
      exact absurd rfl h'
    · rintro ⟨-, h'⟩
      exact absurd h h'
  · exact ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩

theorem rk_pw_mul_le [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {a : List (ℕ × G)}
    (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) (i : ℕ) :
    rk n (WreathRookMonoidAlgebras.mul (pw n i) a) ≤ rk n a := by
  rw [rk, rk, dmn_pw_mul ha]
  exact Finset.card_filter_le _ _

theorem rk_pw_mul_lt [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {a : List (ℕ × G)}
    (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) {i : ℕ} (hi : i ∈ rng a) :
    rk n (WreathRookMonoidAlgebras.mul (pw n i) a) < rk n a := by
  have hi0 : i ≠ 0 := by
    intro h
    simp [rng, h] at hi
  obtain ⟨q, hq, hqi⟩ := (mem_rng hi0).mp hi
  obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hq
  have hjn : j < n := by rw [← length_of_mem ha]; exact hj
  have hget : a.getD j (0, 1) = q := by rw [getD_of_lt _ _ hj, hjq]
  have hv : j + 1 ∈ dmn n a := by
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_pid_iff.mpr (by omega)), ?_⟩
    rw [Nat.add_sub_cancel, hget, hqi]
    exact hi0
  rw [rk, rk, dmn_pw_mul ha]
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
  have := Finset.mem_filter.mp (hsub hv)
  rw [Nat.add_sub_cancel, hget] at this
  exact this.2 hqi

theorem pw_mul_eq [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {a : List (ℕ × G)}
    (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) {i : ℕ} (hi : i ∉ rng a) :
    WreathRookMonoidAlgebras.mul (pw n i) a = a := by
  rw [mul_pw_left ha]
  conv_rhs => rw [← List.map_id a]
  refine List.map_congr_left fun q hq => ?_
  split_ifs with h
  · rcases fst_mem_of_mem ha hq with h' | h'
    · exact h'.symm
    · exact absurd ((mem_rng (h ▸ pid_ne_zero h')).mpr ⟨q, hq, h⟩) hi
  · rfl

end Ranks

section Algebra

variable {G : Type*} [Group G] [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G}
  {F : Type*} [Field F]

/-- An element of `G ≀ R_n` given by a word in its list of elements. -/
def cw {a : List (ℕ × G)} (h : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems) :
    (WreathRookMonoidAlgebras.monoid n eG).Carrier :=
  ⟨a, h⟩

variable (n eG F) in
/-- The basis element `e_a` of `F[G ≀ R_n]`. -/
noncomputable def el (a : (WreathRookMonoidAlgebras.monoid n eG).Carrier) :
    WreathRookMonoidAlgebras n eG F :=
  MonoidAlgebra.single a 1

variable (n eG F) in
/-- The idempotent `e_{p_i}` of the partial identity defined everywhere except at `i`. -/
noncomputable def P (i : ℕ) : WreathRookMonoidAlgebras n eG F :=
  el n eG F (cw (pw_mem n eG i))

theorem el_mul_el (a b : (WreathRookMonoidAlgebras.monoid n eG).Carrier) :
    el n eG F a * el n eG F b = el n eG F (a * b) := by
  simp [el, MonoidAlgebra.single_mul_single]

theorem P_mul_el (i : ℕ) (a : (WreathRookMonoidAlgebras.monoid n eG).Carrier) :
    P n eG F i * el n eG F a = el n eG F (cw ((WreathRookMonoidAlgebras.monoid n eG).mul_mem _ (pw_mem n eG i) _ a.2)) := by
  rw [P, el_mul_el]
  rfl

theorem el_mul_P (a : (WreathRookMonoidAlgebras.monoid n eG).Carrier) (i : ℕ) :
    el n eG F a * P n eG F i = el n eG F (cw ((WreathRookMonoidAlgebras.monoid n eG).mul_mem _ a.2 _ (pw_mem n eG i))) := by
  rw [P, el_mul_el]
  rfl

theorem P_comm (i k : ℕ) : P n eG F i * P n eG F k = P n eG F k * P n eG F i := by
  rw [P, P, el_mul_el, el_mul_el]
  congr 1
  exact Subtype.ext (pw_comm n i k)

theorem P_idem (i : ℕ) : P n eG F i * P n eG F i = P n eG F i := by
  rw [P, el_mul_el]
  congr 1
  exact Subtype.ext (pw_idem n i)

variable (n eG F) in
/-- The factor of `π_X` at the point `v`: `1 - e_{p_v}` for `v ∈ X` and `e_{p_v}` otherwise. -/
noncomputable def qf (X : Finset ℕ) (v : ℕ) : WreathRookMonoidAlgebras n eG F :=
  if v ∈ X then 1 - P n eG F v else P n eG F v

variable (n eG F) in
/-- The idempotent `π_X := ∏_{v ∈ X} (1 - e_{p_v}) ∏_{v ∉ X} e_{p_v}`. -/
noncomputable def pr (X : Finset ℕ) : WreathRookMonoidAlgebras n eG F :=
  ((pid n).map (qf n eG F X)).prod

theorem qf_comm (X Y : Finset ℕ) (v w : ℕ) : Commute (qf n eG F X v) (qf n eG F Y w) := by
  have h : Commute (P n eG F v) (P n eG F w) := P_comm v w
  unfold qf
  split_ifs
  · exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right h)
  · exact (Commute.one_left _).sub_left h
  · exact (Commute.one_right _).sub_right h
  · exact h

theorem prod_mul_prod (l : List ℕ) (X Y : Finset ℕ) :
    (l.map (qf n eG F X)).prod * (l.map (qf n eG F Y)).prod =
      (l.map fun v => qf n eG F X v * qf n eG F Y v).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have hc : Commute (l.map (qf n eG F X)).prod (qf n eG F Y a) :=
      Commute.list_prod_left _ _ fun x hx => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
        exact qf_comm X Y v a
    rw [← ih]
    simp only [mul_assoc]
    rw [← mul_assoc (l.map (qf n eG F X)).prod, hc.eq, mul_assoc]

theorem pr_mul_pr {X Y : Finset ℕ} (hX : X ⊆ (pid n).toFinset) (hY : Y ⊆ (pid n).toFinset)
    (hXY : X ≠ Y) : pr n eG F X * pr n eG F Y = 0 := by
  unfold pr
  rw [prod_mul_prod]
  apply List.prod_eq_zero
  obtain ⟨v, hv⟩ : ∃ v, ¬(v ∈ X ↔ v ∈ Y) :=
    not_forall.mp fun h => hXY (Finset.ext h)
  have hvp : v ∈ pid n := by
    by_cases hx : v ∈ X
    · exact List.mem_toFinset.mp (hX hx)
    · exact List.mem_toFinset.mp (hY (by tauto))
  refine List.mem_map.mpr ⟨v, hvp, ?_⟩
  unfold qf
  by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y
  · tauto
  · simp only [hx, hy, ↓reduceIte]
    rw [sub_mul, one_mul, P_idem, sub_self]
  · simp only [hx, hy, ↓reduceIte]
    rw [mul_sub, mul_one, P_idem, sub_self]
  · tauto

variable (n eG F) in
/-- The span of the basis elements `e_b` of rank less than `r`. -/
noncomputable def J (r : ℕ) : Submodule F (WreathRookMonoidAlgebras n eG F) :=
  Submodule.span F (el n eG F '' {b | rk n b.1 < r})

theorem el_mem_J {r : ℕ} {b : (WreathRookMonoidAlgebras.monoid n eG).Carrier}
    (h : rk n b.1 < r) : el n eG F b ∈ J n eG F r :=
  Submodule.subset_span ⟨b, h, rfl⟩

theorem P_mul_mem_J {r : ℕ} (i : ℕ) {x : WreathRookMonoidAlgebras n eG F}
    (hx : x ∈ J n eG F r) : P n eG F i * x ∈ J n eG F r := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, rfl⟩ := hy
    rw [P_mul_el]
    exact el_mem_J (lt_of_le_of_lt (rk_pw_mul_le b.2 i) hb)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hx

theorem mul_P_mem_J {r : ℕ} (i : ℕ) {x : WreathRookMonoidAlgebras n eG F}
    (hx : x ∈ J n eG F r) : x * P n eG F i ∈ J n eG F r := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, rfl⟩ := hy
    rw [el_mul_P]
    exact el_mem_J (lt_of_le_of_lt (rk_mul_pw_le b.2 i) hb)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

theorem left_step {a : (WreathRookMonoidAlgebras.monoid n eG).Carrier}
    {y : WreathRookMonoidAlgebras n eG F} (hy : y - el n eG F a ∈ J n eG F (rk n a.1)) (v : ℕ) :
    qf n eG F (rng a.1) v * y - el n eG F a ∈ J n eG F (rk n a.1) := by
  unfold qf
  split_ifs with hv
  · have h1 : P n eG F v * el n eG F a ∈ J n eG F (rk n a.1) := by
      rw [P_mul_el]
      exact el_mem_J (rk_pw_mul_lt a.2 hv)
    have : (1 - P n eG F v) * y - el n eG F a =
        (y - el n eG F a) - P n eG F v * (y - el n eG F a) - P n eG F v * el n eG F a := by
      simp only [sub_mul, mul_sub, one_mul]
      abel
    rw [this]
    exact sub_mem (sub_mem hy (P_mul_mem_J v hy)) h1
  · have h1 : P n eG F v * el n eG F a = el n eG F a := by
      rw [P_mul_el]
      congr 1
      exact Subtype.ext (pw_mul_eq a.2 hv)
    have : P n eG F v * y - el n eG F a = P n eG F v * (y - el n eG F a) := by
      rw [mul_sub, h1]
    rw [this]
    exact P_mul_mem_J v hy

theorem right_step {a : (WreathRookMonoidAlgebras.monoid n eG).Carrier}
    {y : WreathRookMonoidAlgebras n eG F} (hy : y - el n eG F a ∈ J n eG F (rk n a.1)) (v : ℕ) :
    y * qf n eG F (dmn n a.1) v - el n eG F a ∈ J n eG F (rk n a.1) := by
  unfold qf
  split_ifs with hv
  · have h1 : el n eG F a * P n eG F v ∈ J n eG F (rk n a.1) := by
      rw [el_mul_P]
      exact el_mem_J (rk_mul_pw_lt a.2 hv)
    have : y * (1 - P n eG F v) - el n eG F a =
        (y - el n eG F a) - (y - el n eG F a) * P n eG F v - el n eG F a * P n eG F v := by
      simp only [sub_mul, mul_sub, mul_one]
      abel
    rw [this]
    exact sub_mem (sub_mem hy (mul_P_mem_J v hy)) h1
  · have h1 : el n eG F a * P n eG F v = el n eG F a := by
      rw [el_mul_P]
      congr 1
      exact Subtype.ext (mul_pw_eq a.2 hv)
    have : y * P n eG F v - el n eG F a = (y - el n eG F a) * P n eG F v := by
      rw [sub_mul, h1]
    rw [this]
    exact mul_P_mem_J v hy

theorem left_list {a : (WreathRookMonoidAlgebras.monoid n eG).Carrier} (l : List ℕ)
    {y : WreathRookMonoidAlgebras n eG F} (hy : y - el n eG F a ∈ J n eG F (rk n a.1)) :
    (l.map (qf n eG F (rng a.1))).prod * y - el n eG F a ∈ J n eG F (rk n a.1) := by
  induction l with
  | nil => simpa using hy
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact left_step ih v

theorem right_list {a : (WreathRookMonoidAlgebras.monoid n eG).Carrier} (l : List ℕ) :
    ∀ y : WreathRookMonoidAlgebras n eG F, y - el n eG F a ∈ J n eG F (rk n a.1) →
      y * (l.map (qf n eG F (dmn n a.1))).prod - el n eG F a ∈ J n eG F (rk n a.1) := by
  induction l with
  | nil =>
    intro y hy
    simpa using hy
  | cons v l ih =>
    intro y hy
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    exact ih _ (right_step hy v)

variable (n eG F) in
/-- The element `π_{im a} e_a π_{dom a}` of the groupoid basis. -/
noncomputable def gb (a : (WreathRookMonoidAlgebras.monoid n eG).Carrier) :
    WreathRookMonoidAlgebras n eG F :=
  pr n eG F (rng a.1) * el n eG F a * pr n eG F (dmn n a.1)

theorem gb_sub_mem (a : (WreathRookMonoidAlgebras.monoid n eG).Carrier) :
    gb n eG F a - el n eG F a ∈ J n eG F (rk n a.1) :=
  right_list _ _ (left_list _ (by simp))

theorem gb_mul_gb {a b : (WreathRookMonoidAlgebras.monoid n eG).Carrier}
    (h : dmn n a.1 ≠ rng b.1) : gb n eG F a * gb n eG F b = 0 := by
  unfold gb
  have h0 := pr_mul_pr (F := F) (eG := eG) (dmn_subset n a.1) (rng_subset b.2) h
  calc _ = pr n eG F (rng a.1) * el n eG F a * (pr n eG F (dmn n a.1) * pr n eG F (rng b.1)) *
        el n eG F b * pr n eG F (dmn n b.1) := by simp only [mul_assoc]
    _ = 0 := by rw [h0]; simp

theorem el_mem_span (r : ℕ) : ∀ a : (WreathRookMonoidAlgebras.monoid n eG).Carrier,
    rk n a.1 = r → el n eG F a ∈ Submodule.span F (Set.range (gb n eG F)) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro a ha
    have hJ : J n eG F r ≤ Submodule.span F (Set.range (gb n eG F)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b, hb, rfl⟩
      exact ih _ hb b rfl
    have h1 := hJ (ha ▸ gb_sub_mem a)
    have h2 : gb n eG F a ∈ Submodule.span F (Set.range (gb n eG F)) :=
      Submodule.subset_span ⟨a, rfl⟩
    simpa using sub_mem h2 h1

end Algebra

section Decomposition

variable {G : Type*} [Group G] [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G}
  {F : Type*} [Field F]

theorem span_gb : ⊤ ≤ Submodule.span F (Set.range (gb n eG F)) := by
  rw [← ((WreathRookMonoidAlgebras.monoid n eG).basis F).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [ListMonoid.basis_apply]
  exact el_mem_span _ _ rfl

theorem exists_forms : ∃ α : Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length →
    (WreathRookMonoidAlgebras n eG F →ₗ[F] F), ∀ x, x = ∑ i, α i x •
      gb n eG F ((WreathRookMonoidAlgebras.monoid n eG).equivFin.symm i) := by
  set u := (WreathRookMonoidAlgebras.monoid n eG).equivFin.symm
  let Φ : (Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length → F) →ₗ[F]
      WreathRookMonoidAlgebras n eG F :=
    ∑ i, (LinearMap.proj i).smulRight (gb n eG F (u i))
  have hΦ : ∀ c, Φ c = ∑ i, c i • gb n eG F (u i) := fun c => by simp [Φ]
  have hsurj : Function.Surjective Φ := by
    intro x
    have hx : x ∈ Submodule.span F (Set.range (gb n eG F)) := span_gb trivial
    have hr : Set.range (fun i => gb n eG F (u i)) = Set.range (gb n eG F) :=
      u.surjective.range_comp (gb n eG F)
    rw [← hr] at hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
    exact ⟨c, by rw [hΦ, hc]⟩
  obtain ⟨σ, hσ⟩ := Φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨fun i => (LinearMap.proj i).comp σ, fun x => ?_⟩
  have h := LinearMap.congr_fun hσ x
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
  rw [hΦ] at h
  simpa using h.symm

theorem bilinearRank_le_pairs :
    OpenTanuki.bilinearRank (wreathRookMonoidMultiplication n eG F) ≤
      (Finset.univ.filter fun p : Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length ×
        Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length =>
          dmn n ((WreathRookMonoidAlgebras.monoid n eG).equivFin.symm p.1).1 =
            rng ((WreathRookMonoidAlgebras.monoid n eG).equivFin.symm p.2).1).card := by
  set u := (WreathRookMonoidAlgebras.monoid n eG).equivFin.symm
  obtain ⟨α, hα⟩ := exists_forms (n := n) (eG := eG) (F := F)
  refine OpenTanuki.bilinearRank_le_card_of_eq_sum _ (fun p => α p.1) (fun p => α p.2)
    (fun p => gb n eG F (u p.1) * gb n eG F (u p.2)) fun x y => ?_
  change x * y = _
  conv_lhs => rw [hα x, hα y]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_mul_smul_comm]
  split_ifs with h
  · rfl
  · rw [gb_mul_gb h, smul_zero]

end Decomposition

section Count2

variable {G : Type*}

/-- The rank of a word as the number of its defined entries. -/
def rk' (w : List (ℕ × G)) : ℕ := w.countP fun q => q.1 ≠ 0

/-- The injective words with image exactly `U`. -/
def Vals (U : Finset ℕ) (w : List (ℕ × G)) : Bool :=
  decide (((w.map Prod.fst).filter (· ≠ 0)).Nodup ∧ rng w = U)

theorem vals_cons_zero (U : Finset ℕ) (w : List (ℕ × G)) {a : ℕ × G} (ha : a.1 = 0) :
    Vals U (a :: w) = Vals U w := by
  unfold Vals rng
  apply decide_eq_decide.mpr
  simp [ha]

theorem vals_cons_ne (U : Finset ℕ) (w : List (ℕ × G)) {a : ℕ × G} (ha : a.1 ≠ 0) :
    Vals U (a :: w) = (decide (a.1 ∈ U) && Vals (U.erase a.1) w) := by
  unfold Vals rng
  rw [← Bool.decide_and]
  apply decide_eq_decide.mpr
  simp only [List.map_cons, List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true,
    ↓reduceIte, List.nodup_cons, List.toFinset_cons]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h3 ▸ Finset.mem_insert_self _ _, h2, ?_⟩
    rw [← h3, Finset.erase_insert]
    simpa using h1
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun hmem => ?_, h2⟩, ?_⟩
    · have : a.1 ∈ ((w.map Prod.fst).filter fun x => decide (x ≠ 0)).toFinset :=
        List.mem_toFinset.mpr hmem
      rw [h3] at this
      simp at this
    · rw [h3, Finset.insert_erase h1]

theorem desc_identity (k u m : ℕ) :
    (k + 1).descFactorial u * m ^ u =
      k.descFactorial u * m ^ u + m * (k.descFactorial (u - 1) * m ^ (u - 1)) * u := by
  rcases u with _ | w
  · simp
  · rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
    rcases le_or_gt w k with hw | hw
    · obtain ⟨d, rfl⟩ : ∃ d, k = w + d := ⟨k - w, by omega⟩
      rw [Nat.descFactorial_succ, show w + d - w = d by omega, pow_succ]
      ring
    · have h0 : k.descFactorial w = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hw
      simp [h0]

theorem countP_pid_mem (n : ℕ) {U : Finset ℕ} (hU : U ⊆ (pid n).toFinset) :
    (pid n).countP (fun v => decide (v ∈ U)) = U.card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_pid n).filter _),
    List.toFinset_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hU h, h⟩⟩

theorem sum_map_ite' (U : Finset ℕ) (m c : ℕ) (l : List ℕ) :
    (l.map fun v => m * if v ∈ U then c else 0).sum = m * c * l.countP (fun v => decide (v ∈ U)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases ha : a ∈ U
    · simp [ha]
      ring
    · simp [ha]

theorem vals_eq [Group G] (n : ℕ) {m : ℕ} (eG : Fin m ≃ G) (k : ℕ) :
    ∀ U : Finset ℕ, U ⊆ (pid n).toFinset →
      (words (WreathRookMonoidAlgebras.letters n eG) k).countP (Vals U) =
        k.descFactorial U.card * m ^ U.card := by
  induction k with
  | zero =>
    intro U _
    by_cases hU : U = ∅
    · subst hU
      simp [words, Vals, rng]
    · obtain ⟨u, hu⟩ : ∃ u, U.card = u + 1 :=
        ⟨U.card - 1, by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU); omega⟩
      have hne : rng ([] : List (ℕ × G)) ≠ U := by
        intro h
        exact hU (by rw [← h]; simp [rng])
      simp [words, Vals, hne, hu]
  | succ k ih =>
    intro U hU
    rw [countP_words_succ]
    generalize hW : words (WreathRookMonoidAlgebras.letters n eG) k = W at ih ⊢
    simp only [WreathRookMonoidAlgebras.letters, List.map_cons, List.sum_cons, sum_flatMap_nat,
      List.map_map]
    have hhead : W.countP (fun w => Vals U ((0, (1 : G)) :: w)) = W.countP (Vals U) :=
      congrArg (fun p => W.countP p) (funext fun w => vals_cons_zero U w rfl)
    rw [hhead, ih U hU]
    have htail : ∀ v ∈ pid n, (((List.finRange m).map ((fun a => W.countP fun w => Vals U (a :: w)) ∘
        fun i => (v, eG i))).sum) =
          m * if v ∈ U then k.descFactorial (U.card - 1) * m ^ (U.card - 1) else 0 := by
      intro v hv
      have hv0 : v ≠ 0 := fun h => pid_ne_zero hv h
      have hc : ∀ i, W.countP (fun w => Vals U ((v, eG i) :: w)) =
          if v ∈ U then k.descFactorial (U.card - 1) * m ^ (U.card - 1) else 0 := by
        intro i
        have : (fun w => Vals U ((v, eG i) :: w)) = fun w => (decide (v ∈ U) && Vals (U.erase v) w) :=
          funext fun w => vals_cons_ne U w (a := (v, eG i)) hv0
        rw [this]
        by_cases hvU : v ∈ U
        · have hsub : U.erase v ⊆ (pid n).toFinset := (Finset.erase_subset v U).trans hU
          simp only [hvU, decide_true, Bool.true_and, ↓reduceIte]
          rw [ih (U.erase v) hsub, Finset.card_erase_of_mem hvU]
        · simp [hvU]
      simp only [Function.comp_def, hc, List.map_const', List.sum_replicate, List.length_finRange,
        smul_eq_mul]
    rw [List.map_congr_left htail, sum_map_ite', countP_pid_mem n hU, desc_identity]

end Count2

section Count3

variable {G : Type*}

/-- The words avoiding `S` with exactly `r` defined entries. -/
def AvR (S : Finset ℕ) (r : ℕ) (w : List (ℕ × G)) : Bool :=
  Avoid S w && decide (rk' w = r)

theorem rk'_cons (a : ℕ × G) (w : List (ℕ × G)) :
    rk' (a :: w) = rk' w + if a.1 ≠ 0 then 1 else 0 := by
  simp [rk', List.countP_cons]

theorem avr_cons_zero {S : Finset ℕ} (h0 : 0 ∉ S) (r : ℕ) (w : List (ℕ × G)) {a : ℕ × G}
    (ha : a.1 = 0) : AvR S r (a :: w) = AvR S r w := by
  simp [AvR, avoid_cons_zero h0 w ha, rk'_cons, ha]

theorem avr_cons_ne_zero (S : Finset ℕ) (w : List (ℕ × G)) {a : ℕ × G} (ha : a.1 ≠ 0) :
    AvR S 0 (a :: w) = false := by
  simp [AvR, rk'_cons, ha]

theorem avr_cons_ne_succ (S : Finset ℕ) (s : ℕ) (w : List (ℕ × G)) {a : ℕ × G} (ha : a.1 ≠ 0) :
    AvR S (s + 1) (a :: w) = (decide (a.1 ∉ S) && AvR (insert a.1 S) s w) := by
  simp only [AvR, avoid_cons_ne S w ha, rk'_cons, ha, ne_eq, not_false_eq_true, ↓reduceIte,
    Nat.add_right_cancel_iff, Bool.and_assoc]

theorem choose_desc_identity (k s N m : ℕ) :
    (k + 1).choose (s + 1) * N.descFactorial (s + 1) * m ^ (s + 1) =
      k.choose (s + 1) * N.descFactorial (s + 1) * m ^ (s + 1) +
        m * (k.choose s * (N - 1).descFactorial s * m ^ s) * N := by
  rcases N with _ | N
  · simp
  · rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel, Nat.choose_succ_succ', pow_succ]
    ring

theorem avr_eq [Group G] (n : ℕ) {m : ℕ} (eG : Fin m ≃ G) (k : ℕ) :
    ∀ S : Finset ℕ, S ⊆ (pid n).toFinset → ∀ r : ℕ,
      (words (WreathRookMonoidAlgebras.letters n eG) k).countP (AvR S r) =
        k.choose r * (n - S.card).descFactorial r * m ^ r := by
  induction k with
  | zero =>
    intro S _ r
    rcases r with _ | s
    · simp [words, AvR, Avoid, rk']
    · simp [words, AvR, rk']
  | succ k ih =>
    intro S hS r
    have h0 : 0 ∉ S := fun h => zero_not_mem_pid n (List.mem_toFinset.mp (hS h))
    rw [countP_words_succ]
    generalize hW : words (WreathRookMonoidAlgebras.letters n eG) k = W at ih ⊢
    simp only [WreathRookMonoidAlgebras.letters, List.map_cons, List.sum_cons, sum_flatMap_nat,
      List.map_map]
    have hhead : W.countP (fun w => AvR S r ((0, (1 : G)) :: w)) = W.countP (AvR S r) :=
      congrArg (fun p => W.countP p) (funext fun w => avr_cons_zero h0 r w rfl)
    rw [hhead, ih S hS r]
    rcases r with _ | s
    · have htail : ∀ v ∈ pid n, (((List.finRange m).map
          ((fun a => W.countP fun w => AvR S 0 (a :: w)) ∘ fun i => (v, eG i))).sum) = 0 := by
        intro v hv
        have hv0 : v ≠ 0 := fun h => pid_ne_zero hv h
        simp [Function.comp_def, avr_cons_ne_zero S _ (a := (v, _)) hv0]
      rw [List.map_congr_left htail]
      simp
    · have htail : ∀ v ∈ pid n, (((List.finRange m).map
          ((fun a => W.countP fun w => AvR S (s + 1) (a :: w)) ∘ fun i => (v, eG i))).sum) =
            m * if v ∈ S then 0 else k.choose s * (n - S.card - 1).descFactorial s * m ^ s := by
        intro v hv
        have hv0 : v ≠ 0 := fun h => pid_ne_zero hv h
        have hc : ∀ i, W.countP (fun w => AvR S (s + 1) ((v, eG i) :: w)) =
            if v ∈ S then 0 else k.choose s * (n - S.card - 1).descFactorial s * m ^ s := by
          intro i
          have : (fun w => AvR S (s + 1) ((v, eG i) :: w)) =
              fun w => (decide (v ∉ S) && AvR (insert v S) s w) :=
            funext fun w => avr_cons_ne_succ S s w (a := (v, eG i)) hv0
          rw [this]
          by_cases hvS : v ∈ S
          · simp [hvS]
          · have hsub : insert v S ⊆ (pid n).toFinset :=
              Finset.insert_subset (List.mem_toFinset.mpr hv) hS
            simp only [hvS, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
            rw [ih (insert v S) hsub s, Finset.card_insert_of_notMem hvS, Nat.sub_sub]
        simp only [Function.comp_def, hc, List.map_const', List.sum_replicate,
          List.length_finRange, smul_eq_mul]
      rw [List.map_congr_left htail, sum_map_ite, countP_pid_not_mem n hS, choose_desc_identity]

theorem countP_range_getD {α : Type*} (w : List α) (p : α → Bool) (d : α) :
    (List.range w.length).countP (fun j => p (w.getD j d)) = w.countP p := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map,
      List.countP_cons, ← ih]
    simp [Function.comp_def]

theorem rk_eq_rk' [Group G] (n : ℕ) {w : List (ℕ × G)} (hw : w.length = n) : rk n w = rk' w := by
  have hd : dmn n w = ((pid n).filter fun v => decide ((w.getD (v - 1) (0, 1)).1 ≠ 0)).toFinset := by
    ext v
    simp [dmn]
  rw [rk, hd, List.toFinset_card_of_nodup ((nodup_pid n).filter _), ← List.countP_eq_length_filter,
    pid, List.countP_map, rk', ← countP_range_getD w _ (0, 1), hw]
  simp [Function.comp_def]

end Count3

section Pairs

variable {G : Type*} [Group G] [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G}

theorem card_filter_get {α : Type*} (l : List α) (Q : α → Bool) :
    (Finset.univ.filter fun j : Fin l.length => Q (l.get j) = true).card = l.countP Q := by
  rw [Finset.card_filter]
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : (∑ i : Fin (a :: l).length, if Q ((a :: l).get i) = true then 1 else 0) =
        ∑ i : Fin (l.length + 1), if Q ((a :: l).get i) = true then 1 else 0 := rfl
    rw [e, Fin.sum_univ_succ, List.countP_cons, ← ih]
    cases hq : Q a <;> simp [hq, add_comm]

theorem countP_elems (Q : List (ℕ × G) → Bool) :
    (WreathRookMonoidAlgebras.monoid n eG).elems.countP Q =
      (words (WreathRookMonoidAlgebras.letters n eG) n).countP
        (fun w => WreathRookMonoidAlgebras.IsInjective w && Q w) := by
  change ((words _ n).filter WreathRookMonoidAlgebras.IsInjective).countP Q = _
  rw [List.countP_filter]
  congr 1
  funext w
  exact Bool.and_comm _ _

omit [Group G] [DecidableEq G] in
theorem isInjective_eq (w : List (ℕ × G)) :
    WreathRookMonoidAlgebras.IsInjective w = Avoid ∅ w := by
  simp [Avoid, WreathRookMonoidAlgebras.IsInjective]

theorem card_rng_fiber {U : Finset ℕ} (hU : U ⊆ (pid n).toFinset) :
    (Finset.univ.filter fun j : Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length =>
      rng ((WreathRookMonoidAlgebras.monoid n eG).equivFin.symm j).1 = U).card =
        n.descFactorial U.card * m ^ U.card := by
  have h := card_filter_get (WreathRookMonoidAlgebras.monoid n eG).elems
    (fun b => decide (rng b = U))
  simp only [decide_eq_true_eq] at h
  rw [show (Finset.univ.filter fun j : Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length =>
      rng ((WreathRookMonoidAlgebras.monoid n eG).equivFin.symm j).1 = U) =
      (Finset.univ.filter fun j => rng ((WreathRookMonoidAlgebras.monoid n eG).elems.get j) = U)
      from rfl, h, countP_elems, ← vals_eq n eG n U hU]
  congr 1

theorem card_rk_fiber (r : ℕ) :
    (Finset.univ.filter fun j : Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length =>
      rk' ((WreathRookMonoidAlgebras.monoid n eG).equivFin.symm j).1 = r).card =
        n.choose r * n.descFactorial r * m ^ r := by
  have h := card_filter_get (WreathRookMonoidAlgebras.monoid n eG).elems
    (fun b => decide (rk' b = r))
  simp only [decide_eq_true_eq] at h
  rw [show (Finset.univ.filter fun j : Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length =>
      rk' ((WreathRookMonoidAlgebras.monoid n eG).equivFin.symm j).1 = r) =
      (Finset.univ.filter fun j => rk' ((WreathRookMonoidAlgebras.monoid n eG).elems.get j) = r)
      from rfl, h, countP_elems]
  have := avr_eq n eG n ∅ (Finset.empty_subset _) r
  simp only [Finset.card_empty, Nat.sub_zero] at this
  rw [← this]
  congr 1
  funext w
  simp [AvR, isInjective_eq]

/-- The number of pairs `(a, b)` with `dom a = im b`. -/
theorem card_pairs :
    (Finset.univ.filter fun p : Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length ×
        Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length =>
          dmn n ((WreathRookMonoidAlgebras.monoid n eG).equivFin.symm p.1).1 =
            rng ((WreathRookMonoidAlgebras.monoid n eG).equivFin.symm p.2).1).card =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r * n.descFactorial r * m ^ r) * (n.descFactorial r * m ^ r) := by
  set u := (WreathRookMonoidAlgebras.monoid n eG).equivFin.symm
  have h1 : (Finset.univ.filter fun p : Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length ×
        Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length =>
          dmn n (u p.1).1 = rng (u p.2).1).card =
      ∑ i, n.descFactorial (rk' (u i).1) * m ^ (rk' (u i).1) := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hU := card_rng_fiber (n := n) (eG := eG) (dmn_subset n (u i).1)
    rw [Finset.card_filter] at hU
    have hrk : (dmn n (u i).1).card = rk' (u i).1 :=
      rk_eq_rk' n (length_of_mem (u i).2)
    rw [← hrk, ← hU]
    refine Finset.sum_congr rfl fun j _ => ?_
    show (if dmn n (u i).1 = rng (u j).1 then 1 else 0) =
      (if rng (u j).1 = dmn n (u i).1 then 1 else 0)
    by_cases h : dmn n (u i).1 = rng (u j).1
    · simp [h]
    · have h' : ¬rng (u j).1 = dmn n (u i).1 := fun h' => h h'.symm
      simp [h, h']
  rw [h1]
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin (WreathRookMonoidAlgebras.monoid n eG).elems.length)),
      rk' (u i).1 ∈ Finset.range (n + 1) := by
    intro i _
    have : rk' (u i).1 ≤ n := le_of_le_of_eq List.countP_le_length (length_of_mem (u i).2)
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← card_rk_fiber (n := n) (eG := eG) r, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- The closed form in rational numbers: `∑_k C(n, k)^3 (k! m^k)^2`. -/
theorem pairs_cast (n m : ℕ) :
    ((∑ r ∈ Finset.range (n + 1),
        (n.choose r * n.descFactorial r * m ^ r) * (n.descFactorial r * m ^ r) : ℕ) : ℚ) =
      ∑ k ∈ Finset.Icc 0 n, ((((Nat.factorial n : ℕ) : ℚ) / (((Nat.factorial k : ℕ) : ℚ) *
        ((Nat.factorial (n - k) : ℕ) : ℚ))) ^ 3) * ((((Nat.factorial k : ℕ) : ℚ) * (m : ℚ) ^ k) ^ 2) := by
  rw [Nat.range_succ_eq_Icc_zero]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := (Finset.mem_Icc.mp hk).2
  rw [← Nat.cast_choose ℚ hk', Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

variable {F : Type*} [Field F]

theorem bilinearRank_le_formula :
    ((OpenTanuki.bilinearRank (wreathRookMonoidMultiplication n eG F) : ℕ) : ℚ) ≤
      ∑ k ∈ Finset.Icc 0 n, ((((Nat.factorial n : ℕ) : ℚ) / (((Nat.factorial k : ℕ) : ℚ) *
        ((Nat.factorial (n - k) : ℕ) : ℚ))) ^ 3) * ((((Nat.factorial k : ℕ) : ℚ) * (m : ℚ) ^ k) ^ 2) := by
  have h := bilinearRank_le_pairs (n := n) (eG := eG) (F := F)
  rw [card_pairs] at h
  rw [← pairs_cast]
  exact_mod_cast h

end Pairs

section Std

variable {G : Type*} [Group G]

theorem getD_range_map {n : ℕ} {f : ℕ → ℕ × G} {j : ℕ} (hj : j < n) :
    ((List.range n).map f).getD j (0, 1) = f j := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem mem_of_fun [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} (f : ℕ → ℕ × G)
    (hl : ∀ j < n, f j = (0, 1) ∨ (f j).1 ∈ pid n)
    (hi : ∀ i < n, ∀ j < n, (f i).1 ≠ 0 → (f i).1 = (f j).1 → i = j) :
    (List.range n).map f ∈ (WreathRookMonoidAlgebras.monoid n eG).elems := by
  refine List.mem_filter.mpr ⟨mem_words.mpr ⟨by simp, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact WreathRookMonoidAlgebras.mem_letters.mpr (hl j (List.mem_range.mp hj))
  · simp only [WreathRookMonoidAlgebras.IsInjective, decide_eq_true_eq, List.map_map,
      List.filter_map]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (List.nodup_range.filter _)
    simp only [List.mem_filter, List.mem_range, Function.comp_apply, ne_eq,
      decide_eq_true_eq] at hx hy hxy
    exact hi x hx.1 y hy.1 hx.2 hxy

/-- The entry at position `j` of the word of a permutation `σ` of `{1, …, k}`. -/
def stdE {k : ℕ} (σ : Equiv.Perm (Fin k)) (j : ℕ) : ℕ × G :=
  if h : j < k then (((σ ⟨j, h⟩ : Fin k) : ℕ) + 1, 1) else (0, 1)

/-- The word of a permutation `σ` of `{1, …, k}`, undefined at the points above `k`. -/
def std (n : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) : List (ℕ × G) :=
  (List.range n).map (stdE σ)

theorem std_mem [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {k : ℕ} (hk : k ≤ n)
    (σ : Equiv.Perm (Fin k)) : std n σ ∈ (WreathRookMonoidAlgebras.monoid n eG).elems := by
  refine mem_of_fun _ (fun j hj => ?_) (fun i hi j hj h0 hij => ?_)
  · unfold stdE
    split_ifs with h
    · exact Or.inr (mem_pid_iff.mpr ⟨by omega, by have := (σ ⟨j, h⟩).2; omega⟩)
    · exact Or.inl rfl
  · unfold stdE at h0 hij
    by_cases h1 : i < k
    · by_cases h2 : j < k
      · simp only [h1, h2, dite_true, Nat.add_right_cancel_iff] at hij
        have := σ.injective (Fin.ext hij)
        simpa using this
      · simp [h1, h2] at hij
    · simp [h1] at h0

theorem act_std {n k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    WreathRookMonoidAlgebras.act (std (G := G) n σ) ((j : ℕ) + 1, 1) =
      (((σ j : Fin k) : ℕ) + 1, 1) := by
  rw [WreathRookMonoidAlgebras.act_of_ne _ (Nat.succ_ne_zero _), Nat.add_sub_cancel, std,
    getD_range_map (by omega)]
  simp [stdE, j.2]

theorem std_mul {n k : ℕ} (hk : k ≤ n) (σ τ : Equiv.Perm (Fin k)) :
    WreathRookMonoidAlgebras.mul (std (G := G) n σ) (std n τ) = std n (σ * τ) := by
  rw [WreathRookMonoidAlgebras.mul, show std (G := G) n τ = (List.range n).map (stdE τ) from rfl,
    show std (G := G) n (σ * τ) = (List.range n).map (stdE (σ * τ)) from rfl, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  by_cases h : j < k
  · have e1 : stdE (G := G) τ j = (((τ ⟨j, h⟩ : Fin k) : ℕ) + 1, 1) := by
      simp [stdE, h]
    rw [e1, act_std hk σ (τ ⟨j, h⟩)]
    simp [stdE, h]
  · have e1 : stdE (G := G) τ j = (0, 1) := by simp [stdE, h]
    rw [e1, WreathRookMonoidAlgebras.act_zero]
    simp [stdE, h]

end Std

section Transport

variable {G : Type*} [Group G]

/-- The entry at position `j` of the word of a bijection `e` from `{1, …, k}` onto `X`. -/
def twE {X : Finset ℕ} {k : ℕ} (e : Fin k ≃ X) (j : ℕ) : ℕ × G :=
  if h : j < k then (((e ⟨j, h⟩ : X) : ℕ), 1) else (0, 1)

/-- The word of a bijection `e` from `{1, …, k}` onto `X`. -/
def tw (n : ℕ) {X : Finset ℕ} {k : ℕ} (e : Fin k ≃ X) : List (ℕ × G) :=
  (List.range n).map (twE e)

/-- The entry at position `p` of the word of the inverse of `e`. -/
def tw'E {X : Finset ℕ} {k : ℕ} (e : Fin k ≃ X) (p : ℕ) : ℕ × G :=
  if h : p + 1 ∈ X then (((e.symm ⟨p + 1, h⟩ : Fin k) : ℕ) + 1, 1) else (0, 1)

/-- The word of the inverse of a bijection `e` from `{1, …, k}` onto `X`. -/
def tw' (n : ℕ) {X : Finset ℕ} {k : ℕ} (e : Fin k ≃ X) : List (ℕ × G) :=
  (List.range n).map (tw'E e)

theorem tw_mem [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {X : Finset ℕ} {k : ℕ}
    (hX : X ⊆ (pid n).toFinset) (e : Fin k ≃ X) :
    tw n e ∈ (WreathRookMonoidAlgebras.monoid n eG).elems := by
  refine mem_of_fun _ (fun j _ => ?_) (fun i _ j _ h0 hij => ?_)
  · unfold twE
    split_ifs with h
    · exact Or.inr (List.mem_toFinset.mp (hX (e ⟨j, h⟩).2))
    · exact Or.inl rfl
  · unfold twE at h0 hij
    by_cases h1 : i < k
    · by_cases h2 : j < k
      · simp only [h1, h2, dite_true] at hij
        have := e.injective (Subtype.ext hij)
        simpa using this
      · simp only [h1, h2, dite_true, dite_false] at hij
        exact absurd hij (pid_ne_zero (List.mem_toFinset.mp (hX (e ⟨i, h1⟩).2)))
    · simp [h1] at h0

theorem tw'_mem [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G} {X : Finset ℕ} {k : ℕ}
    (hk : k ≤ n) (e : Fin k ≃ X) :
    tw' n e ∈ (WreathRookMonoidAlgebras.monoid n eG).elems := by
  refine mem_of_fun _ (fun j _ => ?_) (fun i _ j _ h0 hij => ?_)
  · unfold tw'E
    split_ifs with h
    · exact Or.inr (mem_pid_iff.mpr ⟨by omega, by have := (e.symm ⟨j + 1, h⟩).2; omega⟩)
    · exact Or.inl rfl
  · unfold tw'E at h0 hij
    by_cases h1 : i + 1 ∈ X
    · by_cases h2 : j + 1 ∈ X
      · simp only [h1, h2, dite_true, Nat.add_right_cancel_iff] at hij
        have h3 := congrArg Subtype.val (e.symm.injective (Fin.ext hij))
        simp only at h3
        omega
      · simp [h1, h2] at hij
    · simp [h1] at h0

theorem act_tw {n : ℕ} {X : Finset ℕ} {k : ℕ} (hX : X ⊆ (pid n).toFinset) (hk : k ≤ n)
    (e : Fin k ≃ X) (j : Fin k) :
    WreathRookMonoidAlgebras.act (tw (G := G) n e) ((j : ℕ) + 1, 1) = (((e j : X) : ℕ), 1) := by
  rw [WreathRookMonoidAlgebras.act_of_ne _ (Nat.succ_ne_zero _), Nat.add_sub_cancel, tw,
    getD_range_map (by omega)]
  have hne : ((e j : X) : ℕ) ≠ 0 := pid_ne_zero (List.mem_toFinset.mp (hX (e j).2))
  simp [twE, j.2, hne]

theorem act_tw' {n : ℕ} {X : Finset ℕ} {k : ℕ} (hX : X ⊆ (pid n).toFinset) (e : Fin k ≃ X)
    {y : ℕ} (hy : y + 1 ∈ X) :
    WreathRookMonoidAlgebras.act (tw' (G := G) n e) (y + 1, 1) =
      (((e.symm ⟨y + 1, hy⟩ : Fin k) : ℕ) + 1, 1) := by
  have hyn : y < n := by have := mem_pid_iff.mp (List.mem_toFinset.mp (hX hy)); omega
  rw [WreathRookMonoidAlgebras.act_of_ne _ (Nat.succ_ne_zero _), Nat.add_sub_cancel, tw',
    getD_range_map hyn]
  simp [tw'E, hy]

theorem tw'_mul_tw {n : ℕ} {X : Finset ℕ} {k : ℕ} (hX : X ⊆ (pid n).toFinset) (e : Fin k ≃ X) :
    WreathRookMonoidAlgebras.mul (tw' (G := G) n e) (tw n e) = std n (1 : Equiv.Perm (Fin k)) := by
  rw [WreathRookMonoidAlgebras.mul, show tw (G := G) n e = (List.range n).map (twE e) from rfl,
    show std (G := G) n (1 : Equiv.Perm (Fin k)) = (List.range n).map (stdE 1) from rfl,
    List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  by_cases h : j < k
  · have hne : ((e ⟨j, h⟩ : X) : ℕ) ≠ 0 := pid_ne_zero (List.mem_toFinset.mp (hX (e ⟨j, h⟩).2))
    obtain ⟨y, hy⟩ : ∃ y, ((e ⟨j, h⟩ : X) : ℕ) = y + 1 := ⟨((e ⟨j, h⟩ : X) : ℕ) - 1, by omega⟩
    have hyX : y + 1 ∈ X := hy ▸ (e ⟨j, h⟩).2
    have e1 : twE (G := G) e j = (y + 1, 1) := by simp [twE, h, hy]
    rw [e1, act_tw' hX e hyX]
    have e2 : e.symm ⟨y + 1, hyX⟩ = ⟨j, h⟩ := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext hy.symm
    simp [e2, stdE, h]
  · have e1 : twE (G := G) e j = (0, 1) := by simp [twE, h]
    rw [e1, WreathRookMonoidAlgebras.act_zero]
    simp [stdE, h]

end Transport

section Classes

variable {G : Type*} [Group G] [DecidableEq G] [Subsingleton G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G}

/-- The image of the point `x` under a word. -/
def img (a : List (ℕ × G)) (x : ℕ) : ℕ := (a.getD (x - 1) (0, 1)).1

/-- The increasing bijection from `{1, …, |X|}` onto `X`. -/
noncomputable def eX (X : Finset ℕ) : Fin X.card ≃ X := (X.orderIsoOfFin rfl).toEquiv

omit [Subsingleton G] in
theorem img_mem {a : List (ℕ × G)} (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems)
    (hd : dmn n a = rng a) {x : ℕ} (hx : x ∈ dmn n a) : img a x ∈ dmn n a := by
  have hx' := Finset.mem_filter.mp hx
  have hxp : x ∈ pid n := List.mem_toFinset.mp hx'.1
  have hlt : x - 1 < a.length := by rw [length_of_mem ha]; have := mem_pid_iff.mp hxp; omega
  rw [hd]
  refine (mem_rng hx'.2).mpr ⟨a.getD (x - 1) (0, 1), ?_, rfl⟩
  rw [getD_of_lt _ _ hlt]
  exact List.getElem_mem hlt

/-- The permutation of `{1, …, |X|}` induced by a word that permutes its domain `X`. -/
noncomputable def phi {a : List (ℕ × G)} (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems)
    (hd : dmn n a = rng a) (j : Fin (dmn n a).card) : Fin (dmn n a).card :=
  (eX (dmn n a)).symm ⟨img a (eX (dmn n a) j), img_mem ha hd (eX (dmn n a) j).2⟩

omit [Subsingleton G] in
theorem phi_surj {a : List (ℕ × G)} (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems)
    (hd : dmn n a = rng a) : Function.Surjective (phi ha hd) := by
  intro j
  have hy : ((eX (dmn n a) j : dmn n a) : ℕ) ∈ rng a := hd ▸ (eX (dmn n a) j).2
  have hy0 : ((eX (dmn n a) j : dmn n a) : ℕ) ≠ 0 :=
    pid_ne_zero (List.mem_toFinset.mp (dmn_subset n a (eX (dmn n a) j).2))
  obtain ⟨q, hq, hqy⟩ := (mem_rng hy0).mp hy
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hq
  have hpn : p < n := by rw [← length_of_mem ha]; exact hp
  have himg : img a (p + 1) = ((eX (dmn n a) j : dmn n a) : ℕ) := by
    simp only [img, Nat.add_sub_cancel, getD_of_lt _ _ hp, hqy]
  have hx : p + 1 ∈ dmn n a := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (mem_pid_iff.mpr ⟨by omega, by omega⟩), by
      rw [Nat.add_sub_cancel, getD_of_lt _ _ hp, hqy]; exact hy0⟩
  refine ⟨(eX (dmn n a)).symm ⟨p + 1, hx⟩, ?_⟩
  simp only [phi, Equiv.apply_symm_apply]
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext himg

/-- The permutation `phi` as an element of the symmetric group. -/
noncomputable def sig {a : List (ℕ × G)} (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems)
    (hd : dmn n a = rng a) : Equiv.Perm (Fin (dmn n a).card) :=
  Equiv.ofBijective (phi ha hd) (Finite.surjective_iff_bijective.mp (phi_surj ha hd))

omit [DecidableEq G] [Subsingleton G] in
theorem card_dmn_le (n : ℕ) (a : List (ℕ × G)) : (dmn n a).card ≤ n :=
  (Finset.card_le_card (dmn_subset n a)).trans ((List.toFinset_card_le _).trans (length_pid n).le)

theorem word_eq {a : List (ℕ × G)} (ha : a ∈ (WreathRookMonoidAlgebras.monoid n eG).elems)
    (hd : dmn n a = rng a) :
    WreathRookMonoidAlgebras.mul (tw n (eX (dmn n a)))
      (WreathRookMonoidAlgebras.mul (std n (sig ha hd)) (tw' n (eX (dmn n a)))) = a := by
  have hX : dmn n a ⊆ (pid n).toFinset := dmn_subset n a
  have hk : (dmn n a).card ≤ n := card_dmn_le n a
  apply List.ext_getElem
  · simp [WreathRookMonoidAlgebras.mul, tw', length_of_mem ha]
  · intro p h1 h2
    have hp : p < n := by rw [length_of_mem ha] at h2; exact h2
    rw [← getD_of_lt _ (0, 1) h1, ← getD_of_lt _ (0, 1) h2, WreathRookMonoidAlgebras.mul,
      WreathRookMonoidAlgebras.getD_map_act, WreathRookMonoidAlgebras.mul,
      WreathRookMonoidAlgebras.getD_map_act, tw', getD_range_map hp]
    by_cases hpX : p + 1 ∈ dmn n a
    · have e1 : tw'E (G := G) (eX (dmn n a)) p =
          ((((eX (dmn n a)).symm ⟨p + 1, hpX⟩ : Fin _) : ℕ) + 1, 1) := by
        simp [tw'E, hpX]
      rw [e1, act_std hk, act_tw hX hk]
      have e2 : ((eX (dmn n a) (sig ha hd ((eX (dmn n a)).symm ⟨p + 1, hpX⟩)) : dmn n a) : ℕ) =
          img a (p + 1) := by
        simp [sig, phi, Equiv.apply_symm_apply]
      rw [e2]
      refine Prod.ext ?_ (Subsingleton.elim _ _)
      simp [img]
    · have e1 : tw'E (G := G) (eX (dmn n a)) p = (0, 1) := by simp [tw'E, hpX]
      rw [e1, WreathRookMonoidAlgebras.act_zero, WreathRookMonoidAlgebras.act_zero]
      have h0 : (a.getD p (0, 1)).1 = 0 := by
        by_contra h0
        exact hpX (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
          (mem_pid_iff.mpr ⟨by omega, by omega⟩), by rwa [Nat.add_sub_cancel]⟩)
      exact (getD_eq_of_fst ha p h0).symm

end Classes

section Cocenter

variable {G : Type*} [Group G] [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G}
  {K : Type*} [Field K]

variable (n eG K) in
/-- The span of the commutators of `K[G ≀ R_n]`. -/
noncomputable def comm : Submodule K (WreathRookMonoidAlgebras n eG K) :=
  Submodule.span K {z | ∃ x y : WreathRookMonoidAlgebras n eG K, z = x * y - y * x}

theorem commutator_mem (x y : WreathRookMonoidAlgebras n eG K) : x * y - y * x ∈ comm n eG K :=
  Submodule.subset_span ⟨x, y, rfl⟩

theorem el_std_conj {k : ℕ} (hk : k ≤ n) (σ γ : Equiv.Perm (Fin k)) :
    el n eG K (cw (std_mem hk (γ * σ * γ⁻¹))) - el n eG K (cw (std_mem hk σ)) ∈ comm n eG K := by
  have h1 : el n eG K (cw (std_mem (eG := eG) hk (γ * σ))) * el n eG K (cw (std_mem hk γ⁻¹)) =
      el n eG K (cw (std_mem hk (γ * σ * γ⁻¹))) := by
    rw [el_mul_el]
    congr 1
    exact Subtype.ext (std_mul hk _ _)
  have h2 : el n eG K (cw (std_mem (eG := eG) hk γ⁻¹)) * el n eG K (cw (std_mem hk (γ * σ))) =
      el n eG K (cw (std_mem hk σ)) := by
    rw [el_mul_el]
    congr 1
    apply Subtype.ext
    change WreathRookMonoidAlgebras.mul (std n γ⁻¹) (std n (γ * σ)) = std n σ
    rw [std_mul hk, inv_mul_cancel_left]
  rw [← h1, ← h2]
  exact commutator_mem _ _

theorem el_sub_std [Subsingleton G] (a : (WreathRookMonoidAlgebras.monoid n eG).Carrier)
    (hd : dmn n a.1 = rng a.1) :
    el n eG K a - el n eG K (cw (std_mem (card_dmn_le n a.1) (sig a.2 hd))) ∈ comm n eG K := by
  have hX := dmn_subset n a.1
  have hk := card_dmn_le n a.1
  have h1 : el n eG K (cw (tw_mem (eG := eG) hX (eX (dmn n a.1)))) *
      el n eG K (cw ((WreathRookMonoidAlgebras.monoid n eG).mul_mem _
        (std_mem (eG := eG) hk (sig a.2 hd)) _ (tw'_mem (eG := eG) hk (eX (dmn n a.1))))) =
      el n eG K a := by
    rw [el_mul_el]
    congr 1
    exact Subtype.ext (word_eq a.2 hd)
  have h2 : el n eG K (cw ((WreathRookMonoidAlgebras.monoid n eG).mul_mem _
        (std_mem (eG := eG) hk (sig a.2 hd)) _ (tw'_mem (eG := eG) hk (eX (dmn n a.1))))) *
      el n eG K (cw (tw_mem (eG := eG) hX (eX (dmn n a.1)))) =
      el n eG K (cw (std_mem hk (sig a.2 hd))) := by
    rw [el_mul_el]
    congr 1
    apply Subtype.ext
    change WreathRookMonoidAlgebras.mul (WreathRookMonoidAlgebras.mul (std n (sig a.2 hd))
      (tw' n (eX (dmn n a.1)))) (tw n (eX (dmn n a.1))) = std n (sig a.2 hd)
    rw [WreathRookMonoidAlgebras.mul_assoc, tw'_mul_tw hX, std_mul hk, mul_one]
  rw [← h1, ← h2]
  exact commutator_mem _ _

theorem gb_mem_comm (a : (WreathRookMonoidAlgebras.monoid n eG).Carrier)
    (hd : dmn n a.1 ≠ rng a.1) : gb n eG K a ∈ comm n eG K := by
  have h0 : pr n eG K (dmn n a.1) * pr n eG K (rng a.1) = 0 :=
    pr_mul_pr (dmn_subset n a.1) (rng_subset a.2) hd
  have : gb n eG K a = (pr n eG K (rng a.1) * el n eG K a) * pr n eG K (dmn n a.1) -
      pr n eG K (dmn n a.1) * (pr n eG K (rng a.1) * el n eG K a) := by
    rw [← mul_assoc (pr n eG K (dmn n a.1)), h0, zero_mul, sub_zero]
    rfl
  rw [this]
  exact commutator_mem _ _

/-- A representative of a conjugacy class. -/
noncomputable def rep {k : ℕ} (c : ConjClasses (Equiv.Perm (Fin k))) : Equiv.Perm (Fin k) :=
  (ConjClasses.mk_surjective c).choose

theorem mk_rep {k : ℕ} (c : ConjClasses (Equiv.Perm (Fin k))) : ConjClasses.mk (rep c) = c :=
  (ConjClasses.mk_surjective c).choose_spec

variable (n eG K) in
/-- The basis elements of the class representatives of the symmetric groups `S_k`, `k ≤ n`. -/
noncomputable def reps (i : Σ k : Fin (n + 1), ConjClasses (Equiv.Perm (Fin k))) :
    WreathRookMonoidAlgebras n eG K :=
  el n eG K (cw (std_mem (Nat.lt_succ_iff.mp i.1.2) (rep i.2)))

theorem span_reps [Subsingleton G] :
    Submodule.span K (Set.range (reps n eG K)) ⊔ comm n eG K = ⊤ := by
  have key : ∀ r, ∀ a : (WreathRookMonoidAlgebras.monoid n eG).Carrier, rk n a.1 = r →
      el n eG K a ∈ Submodule.span K (Set.range (reps n eG K)) ⊔ comm n eG K := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro a ha
      by_cases hd : dmn n a.1 = rng a.1
      · have hk := card_dmn_le n a.1
        have hr : IsConj (rep (ConjClasses.mk (sig a.2 hd))) (sig a.2 hd) :=
          ConjClasses.mk_eq_mk_iff_isConj.mp (mk_rep _)
        obtain ⟨γ, hγ⟩ := isConj_iff.mp hr
        have h1 := el_sub_std (K := K) a hd
        have h2 := el_std_conj (K := K) (eG := eG) hk (rep (ConjClasses.mk (sig a.2 hd))) γ
        rw [hγ] at h2
        have h3 : el n eG K (cw (std_mem hk (rep (ConjClasses.mk (sig a.2 hd))))) ∈
            Submodule.span K (Set.range (reps n eG K)) :=
          Submodule.subset_span ⟨⟨⟨(dmn n a.1).card, by omega⟩, ConjClasses.mk (sig a.2 hd)⟩, rfl⟩
        have e : el n eG K a = (el n eG K a - el n eG K (cw (std_mem hk (sig a.2 hd)))) +
            (el n eG K (cw (std_mem hk (sig a.2 hd))) -
              el n eG K (cw (std_mem hk (rep (ConjClasses.mk (sig a.2 hd)))))) +
            el n eG K (cw (std_mem hk (rep (ConjClasses.mk (sig a.2 hd))))) := by abel
        rw [e]
        exact add_mem (add_mem (Submodule.mem_sup_right h1) (Submodule.mem_sup_right h2))
          (Submodule.mem_sup_left h3)
      · have hJ : J n eG K r ≤ Submodule.span K (Set.range (reps n eG K)) ⊔ comm n eG K := by
          apply Submodule.span_le.mpr
          rintro _ ⟨b, hb, rfl⟩
          exact ih _ hb b rfl
        have h1 := hJ (ha ▸ gb_sub_mem a)
        have h2 : gb n eG K a ∈ Submodule.span K (Set.range (reps n eG K)) ⊔ comm n eG K :=
          Submodule.mem_sup_right (gb_mem_comm a hd)
        simpa using sub_mem h2 h1
  refine top_unique ?_
  rw [← ((WreathRookMonoidAlgebras.monoid n eG).basis K).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [ListMonoid.basis_apply]
  exact key _ _ rfl

end Cocenter

section Final

open OpenTanuki OpenTanuki.StraightLine

variable {G : Type*} [Group G] [DecidableEq G] {n : ℕ} {m : ℕ} {eG : Fin m ≃ G}

theorem card_conj_le (k : ℕ) : Nat.card (ConjClasses (Equiv.Perm (Fin k))) ≤ 2 ^ (k - 1) := by
  have inj : Function.Injective
      (fun c : ConjClasses (Equiv.Perm (Fin k)) => (rep c).partition) := by
    intro c d h
    have hc : IsConj (rep c) (rep d) := Equiv.Perm.partition_eq_of_isConj.mpr h
    rw [← mk_rep c, ← mk_rep d]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr hc
  calc Nat.card (ConjClasses (Equiv.Perm (Fin k)))
      ≤ Nat.card (Fintype.card (Fin k)).Partition := Nat.card_le_card_of_injective _ inj
    _ = Nat.card k.Partition := by rw [Fintype.card_fin]
    _ ≤ Nat.card (Composition k) :=
        Nat.card_le_card_of_surjective _ Nat.Partition.ofComposition_surj
    _ = 2 ^ (k - 1) := by rw [Nat.card_eq_fintype_card, composition_card]

theorem sum_pow_pred (n : ℕ) : ∑ k ∈ Finset.range (n + 1), 2 ^ (k - 1) = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel, pow_succ]
    ring

theorem card_maximal_le [Subsingleton G] (K : Type*) [Field K] [IsAlgClosed K] :
    Nat.card (MaximalTwoSidedIdeal (WreathRookMonoidAlgebras n eG K)) ≤ 2 ^ n := by
  classical
  have : ∀ k : Fin (n + 1), Fintype (ConjClasses (Equiv.Perm (Fin k))) :=
    fun _ => Fintype.ofFinite _
  have h := card_maximalTwoSidedIdeal_le_of_span K (WreathRookMonoidAlgebras n eG K)
    (reps n eG K) span_reps
  refine h.trans ?_
  rw [Fintype.card_sigma]
  calc ∑ k : Fin (n + 1), Fintype.card (ConjClasses (Equiv.Perm (Fin k)))
      ≤ ∑ k : Fin (n + 1), 2 ^ ((k : ℕ) - 1) :=
        Finset.sum_le_sum fun k _ => by
          rw [← Nat.card_eq_fintype_card]
          exact card_conj_le k
    _ = 2 ^ n := by
        rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ (k - 1)) (n + 1), sum_pow_pred]

theorem qc_map_le (F K : Type*) [Field F] [Field K] [Algebra F K] :
    quadraticComplexity (bilinearPolynomials (LinearMap.mul K (WreathRookMonoidAlgebras n eG K))) ≤
      quadraticComplexity
        (bilinearPolynomials (LinearMap.mul F (WreathRookMonoidAlgebras n eG F))) := by
  rw [quadraticComplexity_bilinearPolynomials_mul ((WreathRookMonoidAlgebras.monoid n eG).basis K),
    quadraticComplexity_bilinearPolynomials_mul ((WreathRookMonoidAlgebras.monoid n eG).basis F)]
  have h := Tensor.quadraticComplexity_map_le (algebraMap F K)
    (structureTensor ((WreathRookMonoidAlgebras.monoid n eG).basis F))
  convert h using 3
  funext i j o
  simp only [structureTensor_apply, ListMonoid.basis_repr_mul]
  split_ifs <;> simp

theorem two_mul_sub_le_qc [Subsingleton G] (F : Type) [Field F] :
    2 * cf m n n - 2 ^ n ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F (WreathRookMonoidAlgebras n eG F))) := by
  have h1 := quadraticComplexity_alderStrassen (AlgebraicClosure F)
    (WreathRookMonoidAlgebras n eG (AlgebraicClosure F))
  have h2 := card_maximal_le (n := n) (eG := eG) (AlgebraicClosure F)
  have h3 := qc_map_le (n := n) (eG := eG) F (AlgebraicClosure F)
  have h4 : Module.finrank (AlgebraicClosure F)
      (WreathRookMonoidAlgebras n eG (AlgebraicClosure F)) = cf m n n := by
    rw [finrank_eq_of_basis (WreathRookMonoidAlgebras.basis n eG _), length_elems]
  omega

theorem cast_sub_le (a b : ℕ) : (a : ℚ) - b ≤ ((a - b : ℕ) : ℚ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    have : (a : ℚ) ≤ b := by exact_mod_cast h
    linarith

end Final

theorem main (n : ℕ) {m : ℕ} (eG : Fin m ≃ (Catalogue.CyclicGroups 1)) (F : Type) [Field F] :
    (((2 : ℚ) * (∑ k ∈ Finset.Icc 0 n, (((((Nat.factorial n : ℕ) : ℚ) / (((Nat.factorial k : ℕ) : ℚ) * ((Nat.factorial (n - k) : ℕ) : ℚ))) ^ 2) * ((Nat.factorial k : ℕ) : ℚ)))) - ((2 : ℚ) ^ n)) ≤ ((OpenTanuki.bilinearRank (Catalogue.wreathRookMonoidMultiplication n eG F) : ℕ) : ℚ) := by
  have hm : m = 1 := by
    simpa using Fintype.card_congr eG
  subst hm
  have : Subsingleton (Catalogue.CyclicGroups 1) :=
    ⟨fun a b => Multiplicative.toAdd.injective (Subsingleton.elim _ _)⟩
  have h := two_mul_sub_le_qc (n := n) (eG := eG) F
  have hq := OpenTanuki.quadraticComplexity_bilinearPolynomials_le_bilinearRank
    (wreathRookMonoidMultiplication n eG F)
  have hc := cf_cast 1 n
  simp only [Nat.cast_one, one_pow, mul_one] at hc
  rw [← hc]
  have hle : 2 * cf 1 n n - 2 ^ n ≤ OpenTanuki.bilinearRank (wreathRookMonoidMultiplication n eG F) :=
    h.trans hq
  have h2 := cast_sub_le (2 * cf 1 n n) (2 ^ n)
  push_cast at h2
  exact h2.trans (by exact_mod_cast hle)

end WreathRookMonoidAlgebras.R022910