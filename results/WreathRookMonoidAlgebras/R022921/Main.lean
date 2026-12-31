import Catalogue.WreathRookMonoidAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Catalogue.CyclicGroups
import Mathlib.Data.Nat.Choose.Cast
import OpenTanuki.Catalogue.SelectionFlattening
import OpenTanuki.Border.Transform
import Mathlib.Algebra.Group.TypeTags.Finite

namespace WreathRookMonoidAlgebras.R022921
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

open Module in
/-- A unital algebra of dimension `d` has border rank at least `d`: multiplying by the unit gives
an identity slice of the structure tensor. -/
theorem le_bilinearBorderRank_of_unit {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]
    [Module.Finite F A] {d : ℕ} (b : Basis (Fin d) F A) :
    d ≤ OpenTanuki.bilinearBorderRank (LinearMap.mul F A) := by
  rw [OpenTanuki.bilinearBorderRank_mul_eq b]
  let c : Matrix (Fin 1) (Fin d) F := fun _ j => b.repr 1 j
  have hT : ∀ i o, Tensor.mapSecond c (structureTensor b) i 0 o = if i = o then 1 else 0 := by
    intro i o
    simp only [Tensor.mapSecond, c, structureTensor_apply]
    have h1 : b i * 1 = ∑ j, b.repr 1 j • (b i * b j) := by
      conv_lhs => rw [← b.sum_repr 1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm]
    have h2 := congrArg (fun x => b.repr x o) h1
    simp only [mul_one, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply] at h2
    rw [← h2]
  have hsel := le_borderRank_of_selection_first (Tensor.mapSecond c (structureTensor b))
    (fun i => (0, i)) (fun i i' => by rw [hT])
  exact hsel.trans (borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapSecond _))

theorem main (n : ℕ) {m : ℕ} (eG : Fin m ≃ (Catalogue.CyclicGroups 2)) (F : Type) [Field F] :
    (∑ k ∈ Finset.Icc 0 n, ((((((Nat.factorial n : ℕ) : ℚ) / (((Nat.factorial k : ℕ) : ℚ) * ((Nat.factorial (n - k) : ℕ) : ℚ))) ^ 2) * ((Nat.factorial k : ℕ) : ℚ)) * ((2 : ℚ) ^ k))) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.wreathRookMonoidMultiplication n eG F) : ℕ) : ℚ) := by
  have hm : m = 2 := by
    simpa using Fintype.card_congr eG
  subst hm
  have hb := le_bilinearBorderRank_of_unit (WreathRookMonoidAlgebras.basis n eG F)
  rw [length_elems] at hb
  have hc := cf_cast 2 n
  simp only [Nat.cast_ofNat] at hc
  rw [← hc]
  exact_mod_cast hb

end WreathRookMonoidAlgebras.R022921