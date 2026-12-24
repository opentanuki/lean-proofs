import Catalogue.PartialCyclicShiftMonoidAlgebras
import Catalogue.Properties.Support.MatricesSemigroups

/-! The properties of the partial cyclic shift monoid algebras `F[PCS_n]` that the record O000291
asserts, and their commutativity, which the record does not state. The algebra is given by the
structure constants `e_σ e_τ := e_{στ}` on the list of partial cyclic shifts, written as words.

* `F[PCS_n]` is unital for every `n` (`isUnital`): the identity word `1 2 ⋯ n` is a cyclic shift
  (`pid_mem_elems`) and is a two-sided identity for the composition of words.
* A word is a partial cyclic shift exactly when its defined values, in the order of its domain,
  are a rotation of a strictly increasing list (`isCyclicShift_iff`), and a sublist of such a list
  is again one (`CycSorted.sublist`). The values of a composite `fg` are the images under `f` of a
  sublist of the values of `g`, and `f` maps a sublist of its domain to a sublist of its values, so
  the composite of two partial cyclic shifts is one (`pmul_mem_elems`), and `F[PCS_n]` is
  associative (`isAssociative`).
* `F[PCS_n]` is commutative for `n ≤ 1` (`isCommutative`), and not commutative for `n ≥ 2`, since
  the partial maps `1 ↦ 1` and `1 ↦ 2` compose to the empty map in one order and to `1 ↦ 2` in
  the other (`not_isCommutative`).

The record's claim that `ℂ[PCS_n]` is semisimple, by Munn's theorem on the algebras of finite
inverse semigroups, is not proved here. -/

namespace Catalogue

open OpenTanuki Properties

namespace PartialCyclicShiftMonoidAlgebras

/-- The partial cyclic shifts of `{1, …, n}` are listed without repetitions. -/
theorem nodup_elems (n : ℕ) : (elems n).Nodup :=
  (nodup_words List.nodup_range n).filter _

/-- A word of length `n` over `0, …, n` that is a cyclic shift lies in `elems n`. -/
theorem mem_elems {n : ℕ} {f : List ℕ} (hl : f.length = n) (hf : ∀ v ∈ f, v ≤ n)
    (hc : IsCyclicShift f = true) : f ∈ elems n :=
  List.mem_filter.2 ⟨mem_words.2 ⟨hl, fun v hv => List.mem_range.2 (Nat.lt_succ_of_le (hf v hv))⟩,
    hc⟩

/-- The identity word `1 2 ⋯ n` is a partial cyclic shift. -/
theorem pid_mem_elems (n : ℕ) : pid n ∈ elems n := by
  refine mem_elems (pid_valid n).1 (pid_valid n).2 ?_
  have hf : (pid n).filter (· != 0) = pid n :=
    List.filter_eq_self.2 fun v hv => by simpa using pid_ne_zero hv
  have hs : (pid n).insertionSort (· ≤ ·) = pid n :=
    List.Pairwise.insertionSort_eq ((pid_pairwise_lt n).imp Nat.le_of_lt)
  simp only [IsCyclicShift, hf, hs, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, beq_iff_eq]
  exact ⟨(pid_pairwise_lt n).imp Nat.ne_of_lt, 0, Nat.succ_pos _, (List.rotate_zero _).symm⟩

/-- `F[PCS_n]` is unital, with the identity word `1 2 ⋯ n` as the index of its identity. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (PartialCyclicShiftMonoidAlgebras n F) := by
  refine listMonoidTensor_isUnital (nodup_elems n) (pid_mem_elems n) (fun f hf => ?_)
    (fun f hf => ?_)
  · simp only [elems, List.mem_filter, mem_words, List.mem_range] at hf
    exact pid_pmul fun v hv => Nat.lt_succ_iff.1 (hf.1.2 v hv)
  · simp only [elems, List.mem_filter, mem_words] at hf
    exact pmul_pid hf.1.1

/-! ### Closure under composition -/

/-- A list is a rotation of a strictly increasing list. -/
def CycSorted (v : List ℕ) : Prop :=
  ∃ S : List ℕ, S.Pairwise (· < ·) ∧ ∃ j, v = S.rotate j

/-- A rotation of a rotated strictly increasing list is one. -/
theorem CycSorted.rotate {v : List ℕ} (h : CycSorted v) (k : ℕ) : CycSorted (v.rotate k) := by
  obtain ⟨S, hS, j, rfl⟩ := h
  exact ⟨S, hS, j + k, List.rotate_rotate S j k⟩

/-- A sublist of a rotated strictly increasing list is one: the rotation is `B ++ A` for
`S = A ++ B` with every element of `A` below every element of `B`, and a sublist `B' ++ A'` is the
rotation of the increasing list `A' ++ B'`. -/
theorem CycSorted.sublist {v w : List ℕ} (h : CycSorted v) (hw : List.Sublist w v) :
    CycSorted w := by
  obtain ⟨S, hS, j, rfl⟩ := h
  rcases eq_or_ne S [] with rfl | hne
  · rw [List.rotate_nil, List.sublist_nil] at hw
    exact ⟨[], List.Pairwise.nil, 0, by rw [hw]; rfl⟩
  have hlen : j % S.length ≤ S.length := (Nat.mod_lt _ (List.length_pos_of_ne_nil hne)).le
  rw [← List.rotate_mod, List.rotate_eq_drop_append_take hlen] at hw
  obtain ⟨B', A', rfl, hB, hA⟩ := List.sublist_append_iff.1 hw
  have hsplit := hS
  rw [← List.take_append_drop (j % S.length) S, List.pairwise_append] at hsplit
  refine ⟨A' ++ B', List.pairwise_append.2 ⟨hsplit.1.sublist hA, hsplit.2.1.sublist hB,
    fun a ha b hb => hsplit.2.2 a (hA.subset ha) b (hB.subset hb)⟩, A'.length, ?_⟩
  rw [List.rotate_append_length_eq]

/-- A word is a partial cyclic shift exactly when its defined values, in the order of the domain,
are a rotation of a strictly increasing list. -/
theorem isCyclicShift_iff {f : List ℕ} :
    IsCyclicShift f = true ↔ CycSorted (f.filter (· != 0)) := by
  set v := f.filter (· != 0)
  constructor
  · intro h
    simp only [IsCyclicShift, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_range, beq_iff_eq] at h
    obtain ⟨hnd, j, -, hj⟩ := h
    refine ⟨v.insertionSort (· ≤ ·), ?_, j, hj⟩
    exact ((List.pairwise_insertionSort (· ≤ ·) v).and
      ((List.perm_insertionSort (· ≤ ·) v).nodup_iff.2 hnd)).imp fun h => lt_of_le_of_ne h.1 h.2
  · rintro ⟨S, hS, j, hj⟩
    have hnd : v.Nodup := by rw [hj]; exact List.nodup_rotate.2 hS.nodup
    have hsort : v.insertionSort (· ≤ ·) = S := by
      refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ hS fun a => ?_
      · exact ((List.pairwise_insertionSort (· ≤ ·) v).and
          ((List.perm_insertionSort (· ≤ ·) v).nodup_iff.2 hnd)).imp fun h => lt_of_le_of_ne h.1 h.2
      · rw [(List.perm_insertionSort (· ≤ ·) v).mem_iff, hj, (List.rotate_perm S j).mem_iff]
    have hlen : v.length = S.length := by rw [hj, List.length_rotate]
    simp only [IsCyclicShift, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_range, beq_iff_eq]
    rcases eq_or_ne S [] with rfl | hne
    · refine ⟨hnd, 0, Nat.succ_pos _, ?_⟩
      rw [hsort]
      exact hj.trans (List.rotate_nil _)
    · have h2 : (f.filter (· != 0)).length = S.length := hlen
      refine ⟨hnd, j % S.length, by
        have := Nat.mod_lt j (List.length_pos_of_ne_nil hne)
        omega, ?_⟩
      rw [hsort, List.rotate_mod]
      exact hj

/-- A word `f` of length `n` lists the values `f(1), …, f(n)`. -/
theorem map_pid_getD {n : ℕ} {f : List ℕ} (hf : f.length = n) :
    (pid n).map (fun u => f.getD (u - 1) 0) = f := by
  refine List.ext_getElem (by simp [pid, hf]) fun i h₁ h₂ => ?_
  simp [pid, List.getD_eq_getElem?_getD, h₂]

/-- The composite of two partial cyclic shifts is one. The values of `fg`, in the order of its
domain, are the images under `f` of the values of `g` that lie in the domain of `f`: these form a
sublist of the values of `g`, hence a rotation of an increasing list `S`, and `f` maps `S` to a
sublist of its own values, hence again to a rotation of an increasing list. -/
theorem pmul_mem_elems {n : ℕ} {f g : List ℕ} (hf : f ∈ elems n) (hg : g ∈ elems n) :
    pmul f g ∈ elems n := by
  simp only [elems, List.mem_filter, mem_words, List.mem_range] at hf hg
  obtain ⟨⟨hfl, hfv⟩, hfc⟩ := hf
  obtain ⟨⟨hgl, hgv⟩, hgc⟩ := hg
  refine mem_elems (by rw [length_pmul, hgl]) (fun v hv => ?_) ?_
  · rcases mem_pmul hv with h | h
    · omega
    · exact Nat.lt_succ_iff.1 (hfv v h)
  -- the values of `fg` in the order of its domain
  have hvals : ∀ g' : List ℕ, (pmul f g').filter (· != 0) =
      ((g'.filter (· != 0)).filter (fun u => f.getD (u - 1) 0 != 0)).map
        (fun u => f.getD (u - 1) 0) := by
    intro g'
    induction g' with
    | nil => rfl
    | cons u g' ih =>
      simp only [pmul] at ih ⊢
      by_cases hu : u = 0
      · simp only [List.map_cons, hu, ↓reduceIte, List.filter_cons, bne_self_eq_false,
          Bool.false_eq_true]
        exact ih
      · have h1 : (u != 0) = true := by simpa using hu
        by_cases hFu : f.getD (u - 1) 0 = 0
        · simp only [List.map_cons, hu, ↓reduceIte, List.filter_cons, h1, hFu,
            bne_self_eq_false, Bool.false_eq_true]
          exact ih
        · have h2 : (f.getD (u - 1) 0 != 0) = true := by simpa using hFu
          simp only [List.map_cons, hu, ↓reduceIte, List.filter_cons, h1, h2, List.map_cons]
          rw [ih]
  -- they form a sublist of the values of `g`, a rotation of an increasing list `S`
  obtain ⟨S, hS, j, hj⟩ := (isCyclicShift_iff.1 hgc).sublist
    ((List.filter_sublist (p := fun u => f.getD (u - 1) 0 != 0)))
  -- `S` is a sublist of the domain of `f`, so `f` maps it to a sublist of its values
  have hD : (pid n).filter (fun u => f.getD (u - 1) 0 != 0) |>.Pairwise (· < ·) :=
    (pid_pairwise_lt n).filter _
  have hSsub : List.Sublist S ((pid n).filter (fun u => f.getD (u - 1) 0 != 0)) := by
    refine List.sublist_of_subperm_of_pairwise (hS.nodup.subperm fun u hu => ?_) hS hD
    have hu' : u ∈ (g.filter (· != 0)).filter (fun u => f.getD (u - 1) 0 != 0) := by
      rw [hj]
      exact (List.rotate_perm S j).mem_iff.2 hu
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hu'
    obtain ⟨⟨hug, hu0⟩, hFu⟩ := hu'
    refine List.mem_filter.2 ⟨List.mem_map.2 ⟨u - 1, List.mem_range.2 ?_, by omega⟩,
      by simpa using hFu⟩
    have := hgv u hug
    omega
  have hfvals : CycSorted (f.filter (· != 0)) := isCyclicShift_iff.1 hfc
  have himage : CycSorted (S.map fun u => f.getD (u - 1) 0) := by
    refine hfvals.sublist ?_
    conv_rhs => rw [← map_pid_getD hfl]
    rw [List.filter_map]
    exact hSsub.map _
  rw [isCyclicShift_iff, hvals, hj, List.map_rotate]
  exact himage.rotate j

/-- `F[PCS_n]` is associative: composition of partial maps is associative, and the composite of
two partial cyclic shifts is one. -/
theorem isAssociative (n : ℕ) (F : Type*) [Field F] :
    IsAssociative (PartialCyclicShiftMonoidAlgebras n F) :=
  listMonoidTensor_isAssociative (nodup_elems n) (fun _ hf _ hg => pmul_mem_elems hf hg)
    fun f _ g _ h _ => pmul_assoc f g h

/-- `F[PCS_n]` is commutative for `n ≤ 1`, since the partial cyclic shifts then commute. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (F : Type*) [Field F] :
    IsCommutative (PartialCyclicShiftMonoidAlgebras n F) := by
  refine listMonoidTensor_isCommutative ?_
  interval_cases n <;> decide

/-- The word `v 0 ⋯ 0` of length `n ≥ 1` with `1 ≤ v ≤ n` is a partial cyclic shift. -/
theorem pointWord_mem_elems {n v : ℕ} (hn : 1 ≤ n) (hv : 1 ≤ v) (hvn : v ≤ n) :
    pointWord n v ∈ elems n := by
  refine mem_elems (pointWord_valid hn hvn).1 (pointWord_valid hn hvn).2 ?_
  have hf : (pointWord n v).filter (· != 0) = [v] := by
    simp [pointWord, show v ≠ 0 by omega]
  simp only [IsCyclicShift, hf, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range]
  exact ⟨List.nodup_singleton v, 0, by simp, by simp⟩

/-- The empty partial map `0 ⋯ 0` of length `n` is a partial cyclic shift. -/
theorem replicate_zero_mem_elems (n : ℕ) : List.replicate n 0 ∈ elems n := by
  refine mem_elems (by simp) (fun v hv => by rw [List.eq_of_mem_replicate hv]; omega) ?_
  have hf : (List.replicate n 0).filter (· != 0) = [] := by simp
  simp [IsCyclicShift, hf]

/-- `F[PCS_n]` is not commutative for `n ≥ 2`: the partial cyclic shifts `1 ↦ 1` and `1 ↦ 2` do not
commute. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    ¬IsCommutative (PartialCyclicShiftMonoidAlgebras n F) := by
  refine listMonoidTensor_not_isCommutative (nodup_elems n)
    (pointWord_mem_elems (by omega) le_rfl (by omega)) (pointWord_mem_elems (by omega) (by omega) hn)
    ?_ ?_ (pmul_pointWord_ne hn)
  · rw [pmul_pointWord_one_two hn]
    exact replicate_zero_mem_elems n
  · rw [pmul_pointWord_two_one]
    exact pointWord_mem_elems (by omega) (by omega) hn

end PartialCyclicShiftMonoidAlgebras

end Catalogue
