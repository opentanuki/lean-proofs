import OpenTanuki.Coding.GenericReedSolomon
import Mathlib.Algebra.Polynomial.Eval.SMul

/-! The GM-MDS theorem in Lovett's form: Theorem 1.7 of S. Lovett, "MDS matrices over small
fields: a proof of the GM-MDS conjecture", arXiv:1803.02523v2.

Let `F` be a field, let `a_j` (`j ∈ σ`) be the generic points in `K = F(a_j : j ∈ σ)`, and fix a
coordinate `s ∈ σ`. Let `v i` (`i ∈ S`, a finite index set) be multiplicity vectors, let `k` be a
natural number, and for `I ⊆ S` write `⋀ i ∈ I, v i` for the coordinatewise minimum. The family
satisfies Lovett's property `V*(k)` (Definitions 1.4 and 1.6 there) when three conditions hold.
First, every weight `|v i|` is less than `k`. Second, for every nonempty `I ⊆ S`,
`∑ i ∈ I, (k - |v i|) + |⋀ i ∈ I, v i| ≤ k`. Third, every coordinate other than `s` takes only the
values `0` and `1`. The theorem states that the polynomials `X ^ e * ∏ j, (X - a_j) ^ (v i j)`,
for `i ∈ S` and `e < k - |v i|`, are linearly independent over `K`. Equivalently, the spaces
`M_k(v i)` form a direct sum. For indicator vectors of sets `S_i` of size `k - 1`, this is the
algebraic GM-MDS conjecture of Dau, Song and Yuen.

The proof is Lovett's induction on a minimal counterexample, with the measure
`(number of active coordinates other than s) + k + |S| + ∑ i, (k - |v i|)`. Each step reduces the
measure:
- if some coordinate is positive in every vector, divide every root polynomial by the
  corresponding linear factor and lower `k` (Lemma 2.2);
- if some `I` with `2 ≤ |I| < |S|` is tight, replace its vectors by their meet, and treat `I`
  separately (Lemma 2.4);
- otherwise some `v i₀` has `v i₀ s = 0`; if it vanishes at an active coordinate `j₀ ≠ s`, merge
  `j₀` into `s` by substituting `a_s` for `a_{j₀}`, and use that linear independence is reflected
  along the substitution (Lemma 2.5);
- otherwise the root polynomial of `v i₀` does not vanish at `a_s`, while every other vector has a
  positive `s`-coordinate, so `v i₀` contributes one new dimension; either raise its
  `s`-coordinate or remove it (the final steps of Lovett's induction).
The induction keeps the finite type `σ` fixed, so merged coordinates stay in `σ` as inactive
ones. -/

open Polynomial Module

namespace OpenTanuki.Coding

/-! ## Meets of multiplicity vectors -/

section Meet

variable {σ ι : Type*} [Fintype σ]

/-- The coordinatewise minimum of the vectors `v i` for `i ∈ I`, and `0` when `I` is empty. -/
noncomputable def meet (I : Finset ι) (v : ι → σ → ℕ) : σ → ℕ :=
  fun j => sInf ((fun i => v i j) '' (I : Set ι))

omit [Fintype σ] in
theorem meet_le {I : Finset ι} (v : ι → σ → ℕ) {i : ι} (hi : i ∈ I) : meet I v ≤ v i :=
  fun _ => Nat.sInf_le ⟨i, hi, rfl⟩

omit [Fintype σ] in
theorem le_meet {I : Finset ι} (hI : I.Nonempty) (v : ι → σ → ℕ) {u : σ → ℕ}
    (h : ∀ i ∈ I, u ≤ v i) : u ≤ meet I v := by
  intro j
  obtain ⟨i0, hi0⟩ := hI
  exact le_csInf ⟨v i0 j, i0, hi0, rfl⟩ fun b ⟨i, hi, hb⟩ => hb ▸ h i hi j

omit [Fintype σ] in
theorem exists_meet_eq {I : Finset ι} (hI : I.Nonempty) (v : ι → σ → ℕ) (j : σ) :
    ∃ i ∈ I, meet I v j = v i j := by
  obtain ⟨i0, hi0⟩ := hI
  obtain ⟨i, hi, h⟩ := Nat.sInf_mem (s := (fun i => v i j) '' (I : Set ι)) ⟨v i0 j, i0, hi0, rfl⟩
  exact ⟨i, hi, h.symm⟩

omit [Fintype σ] in
theorem meet_singleton (v : ι → σ → ℕ) (i : ι) : meet {i} v = v i :=
  le_antisymm (meet_le v (Finset.mem_singleton_self i))
    (le_meet (Finset.singleton_nonempty i) v fun i' hi' => by
      rw [Finset.mem_singleton.mp hi'])

omit [Fintype σ] in
theorem meet_congr {I : Finset ι} {v w : ι → σ → ℕ} (h : ∀ i ∈ I, v i = w i) :
    meet I v = meet I w := by
  ext j
  simp only [meet]
  congr 1
  ext x
  simp only [Set.mem_image, Finset.mem_coe]
  exact ⟨fun ⟨i, hi, hx⟩ => ⟨i, hi, by rw [← h i hi]; exact hx⟩,
    fun ⟨i, hi, hx⟩ => ⟨i, hi, by rw [h i hi]; exact hx⟩⟩

omit [Fintype σ] in
theorem meet_union [DecidableEq ι] {I J : Finset ι} (hI : I.Nonempty) (hJ : J.Nonempty)
    (v : ι → σ → ℕ) : meet (I ∪ J) v = meet I v ⊓ meet J v := by
  apply le_antisymm
  · exact le_inf (le_meet hI v fun i hi => meet_le v (Finset.mem_union_left J hi))
      (le_meet hJ v fun i hi => meet_le v (Finset.mem_union_right I hi))
  · refine le_meet (hI.mono Finset.subset_union_left) v fun i hi => ?_
    rcases Finset.mem_union.mp hi with h | h
    · exact inf_le_left.trans (meet_le v h)
    · exact inf_le_right.trans (meet_le v h)

theorem wt_meet_le {I : Finset ι} (v : ι → σ → ℕ) {i : ι} (hi : i ∈ I) :
    wt (meet I v) ≤ wt (v i) :=
  wt_mono (meet_le v hi)

end Meet

/-! ## Lovett's property `V*(k)` -/

section Conditions

variable {σ ι : Type*} [Fintype σ]

/-- Lovett's property `V*(k)` (Definition 1.6 of arXiv:1803.02523) for the vectors `v i` with
`i ∈ S`, with distinguished coordinate `s`: every weight is less than `k`; for every nonempty
`I ⊆ S`, `∑ i ∈ I, (k - |v i|) + |⋀ i ∈ I, v i| ≤ k`; and every coordinate other than `s` takes
only the values `0` and `1`. -/
structure VStar (s : σ) (k : ℕ) (v : ι → σ → ℕ) (S : Finset ι) : Prop where
  wt_lt : ∀ i ∈ S, wt (v i) < k
  sum_add_wt_meet_le : ∀ I ⊆ S, I.Nonempty → ∑ i ∈ I, (k - wt (v i)) + wt (meet I v) ≤ k
  le_one : ∀ i ∈ S, ∀ j, j ≠ s → v i j ≤ 1

/-- Lemma 2.1 of arXiv:1803.02523: under `V*(k)`, no vector of the family lies below another
member of the family. -/
theorem VStar.not_le [DecidableEq ι] {s : σ} {k : ℕ} {v : ι → σ → ℕ} {S : Finset ι}
    (hV : VStar s k v S) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) : ¬ v i ≤ v j := by
  intro hle
  have hI : ({i, j} : Finset ι) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hi
    · rw [Finset.mem_singleton.mp hx]; exact hj
  have h := hV.sum_add_wt_meet_le {i, j} hI (Finset.insert_nonempty _ _)
  have hm : meet {i, j} v = v i :=
    le_antisymm (meet_le v (Finset.mem_insert_self _ _))
      (le_meet (Finset.insert_nonempty _ _) v fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact le_rfl
        · rw [Finset.mem_singleton.mp hx]; exact hle)
  rw [hm, Finset.sum_pair hij] at h
  have := hV.wt_lt i hi
  have := hV.wt_lt j hj
  omega

theorem VStar.mono {s : σ} {k : ℕ} {v : ι → σ → ℕ} {S T : Finset ι} (hV : VStar s k v S)
    (hT : T ⊆ S) : VStar s k v T where
  wt_lt i hi := hV.wt_lt i (hT hi)
  sum_add_wt_meet_le I hI hne := hV.sum_add_wt_meet_le I (hI.trans hT) hne
  le_one i hi := hV.le_one i (hT hi)

/-- The number of coordinates other than `s` on which some vector `v i` with `i ∈ S` is
nonzero. -/
noncomputable def activeCount [DecidableEq σ] (s : σ) (v : ι → σ → ℕ) (S : Finset ι) : ℕ :=
  (Finset.univ.filter fun j => j ≠ s ∧ ∃ i ∈ S, v i j ≠ 0).card

theorem activeCount_mono [DecidableEq σ] (s : σ) {v w : ι → σ → ℕ} {S T : Finset ι}
    (h : ∀ i ∈ T, ∀ j, j ≠ s → w i j ≠ 0 → ∃ i' ∈ S, v i' j ≠ 0) :
    activeCount s w T ≤ activeCount s v S := by
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  obtain ⟨hjs, i, hi, hw⟩ := hj
  exact ⟨hjs, h i hi j hjs hw⟩

end Conditions

/-! ## Merging a coordinate into the distinguished one -/

section Merge

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The vector obtained from `u` by adding coordinate `j` to coordinate `s` and setting
coordinate `j` to zero. -/
def mergeVec (s j : σ) (u : σ → ℕ) : σ → ℕ :=
  fun t => if t = s then u s + u j else if t = j then 0 else u t

/-- The map sending `j` to `s` and fixing every other element. -/
def mergeMap (s j : σ) : σ → σ := fun t => if t = j then s else t

omit [Fintype σ] in
theorem mergeVec_self (s j : σ) (u : σ → ℕ) : mergeVec s j u s = u s + u j := by
  simp [mergeVec]

omit [Fintype σ] in
theorem mergeVec_right {s j : σ} (hsj : s ≠ j) (u : σ → ℕ) : mergeVec s j u j = 0 := by
  simp [mergeVec, hsj.symm]

omit [Fintype σ] in
theorem mergeVec_of_ne {s j t : σ} (hts : t ≠ s) (htj : t ≠ j) (u : σ → ℕ) :
    mergeVec s j u t = u t := by
  simp [mergeVec, hts, htj]

theorem sum_split {M : Type*} [AddCommMonoid M] {s j : σ} (hsj : s ≠ j) (f : σ → M) :
    ∑ t, f t = f s + (f j + ∑ t ∈ (Finset.univ.erase s).erase j, f t) := by
  rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsj.symm, Finset.mem_univ j⟩),
    Finset.add_sum_erase _ _ (Finset.mem_univ s)]

theorem prod_split {M : Type*} [CommMonoid M] {s j : σ} (hsj : s ≠ j) (f : σ → M) :
    ∏ t, f t = f s * (f j * ∏ t ∈ (Finset.univ.erase s).erase j, f t) := by
  rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hsj.symm, Finset.mem_univ j⟩),
    Finset.mul_prod_erase _ _ (Finset.mem_univ s)]

theorem mem_rest {s j t : σ} (ht : t ∈ (Finset.univ.erase s).erase j) : t ≠ s ∧ t ≠ j := by
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
  exact ⟨ht.2, ht.1⟩

theorem wt_mergeVec {s j : σ} (hsj : s ≠ j) (u : σ → ℕ) : wt (mergeVec s j u) = wt u := by
  rw [wt, wt, sum_split hsj, sum_split hsj (fun t => u t)]
  have hrest : ∑ t ∈ (Finset.univ.erase s).erase j, mergeVec s j u t =
      ∑ t ∈ (Finset.univ.erase s).erase j, u t :=
    Finset.sum_congr rfl fun t ht => by simp [mergeVec, (mem_rest ht).1, (mem_rest ht).2]
  rw [hrest]
  simp [mergeVec, hsj.symm, add_assoc]

theorem rootPoly_comp_mergeMap {R : Type*} [CommRing R] {s j : σ} (hsj : s ≠ j) (b : σ → R)
    (u : σ → ℕ) : rootPoly (b ∘ mergeMap s j) u = rootPoly b (mergeVec s j u) := by
  rw [rootPoly, rootPoly, prod_split hsj,
    prod_split hsj (fun t => (X - C (b t)) ^ mergeVec s j u t)]
  have hrest : ∏ t ∈ (Finset.univ.erase s).erase j, (X - C ((b ∘ mergeMap s j) t)) ^ u t =
      ∏ t ∈ (Finset.univ.erase s).erase j, (X - C (b t)) ^ mergeVec s j u t :=
    Finset.prod_congr rfl fun t ht => by
      simp [mergeMap, mergeVec, (mem_rest ht).1, (mem_rest ht).2]
  rw [hrest]
  simp [mergeMap, mergeVec, hsj, hsj.symm, pow_add, mul_assoc]

end Merge

/-! ## Lovett's induction -/

section Lovett

variable (F : Type*) [Field F] {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]

/-- The inequality proved by Lovett's induction. -/
def LBound (k : ℕ) (v : ι → σ → ℕ) (S : Finset ι) : Prop :=
  ∑ i ∈ S, (k - wt (v i)) ≤
    finrank (FractionRing (MvPolynomial σ F)) ↥(⨆ i ∈ S, rootSpace (genericPoint F σ) k (v i))

/-- The measure that decreases in Lovett's induction. -/
noncomputable def meas (s : σ) (k : ℕ) (v : ι → σ → ℕ) (S : Finset ι) : ℕ :=
  activeCount s v S + k + S.card + ∑ i ∈ S, (k - wt (v i))

variable {F}

/-- The induction hypothesis of Lovett's induction. -/
def LIH (F : Type*) [Field F] (s : σ) (k : ℕ) (v : ι → σ → ℕ) (S : Finset ι) : Prop :=
  ∀ (k' : ℕ) (v' : ι → σ → ℕ) (S' : Finset ι), meas s k' v' S' < meas s k v S →
    VStar s k' v' S' → LBound F k' v' S'

omit [DecidableEq ι] in
/-- Lemma 2.2 of arXiv:1803.02523: if some coordinate is positive in every vector, divide every
root polynomial by the corresponding linear factor and lower `k` by one. -/
theorem step_common {s : σ} {k : ℕ} {v : ι → σ → ℕ} {S : Finset ι} (hV : VStar s k v S)
    (IH : LIH F s k v S) (hS : S.Nonempty) {j : σ} (hj : ∀ i ∈ S, 1 ≤ v i j) :
    LBound F k v S := by
  set v' : ι → σ → ℕ := fun i => v i - Pi.single j 1 with hv'
  have hwt1 : ∀ i ∈ S, 1 ≤ wt (v i) := fun i hi => (hj i hi).trans
    (Finset.single_le_sum (f := v i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  obtain ⟨i0, hi0⟩ := hS
  have hk : 1 ≤ k := (hwt1 i0 hi0).trans (hV.wt_lt i0 hi0).le
  have hwt : ∀ i ∈ S, wt (v' i) = wt (v i) - 1 := fun i hi => wt_sub_single (hj i hi)
  have hterm : ∀ i ∈ S, k - 1 - wt (v' i) = k - wt (v i) := fun i hi => by
    rw [hwt i hi]; have := hwt1 i hi; omega
  have hV' : VStar s (k - 1) v' S := by
    refine ⟨fun i hi => ?_, fun I hI hne => ?_, fun i hi t ht => ?_⟩
    · rw [hwt i hi]; have := hV.wt_lt i hi; have := hwt1 i hi; omega
    · have hle : meet I v' ≤ meet I v - (Pi.single j 1 : σ → ℕ) := by
        intro t
        obtain ⟨i, hi, he⟩ := exists_meet_eq hne v t
        calc meet I v' t ≤ v' i t := meet_le v' hi t
          _ = meet I v t - (Pi.single j 1 : σ → ℕ) t := by simp only [hv', Pi.sub_apply, he]
      have hmj : 1 ≤ meet I v j := le_meet hne v (u := Pi.single j 1)
        (fun i hi t => by
          by_cases h : t = j
          · subst h; simpa using hj i (hI hi)
          · simp [h]) j |>.trans_eq' (by simp)
      have hw := wt_mono hle
      rw [wt_sub_single hmj] at hw
      have h := hV.sum_add_wt_meet_le I hI hne
      rw [Finset.sum_congr rfl fun i hi => hterm i (hI hi)]
      have : 1 ≤ wt (meet I v) := hmj.trans
        (Finset.single_le_sum (f := meet I v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      omega
    · exact (Nat.sub_le _ _).trans (hV.le_one i hi t ht)
  have hmeas : meas s (k - 1) v' S < meas s k v S := by
    have hac : activeCount s v' S ≤ activeCount s v S :=
      activeCount_mono s fun i hi t _ hw => ⟨i, hi, fun h0 => hw (by simp [hv', h0])⟩
    have hsum : ∑ i ∈ S, (k - 1 - wt (v' i)) = ∑ i ∈ S, (k - wt (v i)) :=
      Finset.sum_congr rfl hterm
    unfold meas
    omega
  have hB := IH (k - 1) v' S hmeas hV'
  unfold LBound at hB ⊢
  have hinj : Function.Injective
      (LinearMap.mulLeft (FractionRing (MvPolynomial σ F)) (X - C (genericPoint F σ j))) :=
    fun f g h => mul_left_cancel₀ (X_sub_C_ne_zero _) h
  have heq : (⨆ i ∈ S, rootSpace (genericPoint F σ) k (v i)) =
      (⨆ i ∈ S, rootSpace (genericPoint F σ) (k - 1) (v' i)).map
        (LinearMap.mulLeft _ (X - C (genericPoint F σ j))) := by
    rw [Submodule.map_iSup]
    refine iSup_congr fun i => ?_
    rw [Submodule.map_iSup]
    exact iSup_congr fun hi => rootSpace_eq_map _ k (hj i hi)
  rw [heq, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq,
    ← Finset.sum_congr rfl hterm]
  exact hB

end Lovett

section Lovett

variable {F : Type*} [Field F] {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]

/-- Lemma 2.4 of arXiv:1803.02523: a tight set `I` with `2 ≤ |I| < |S|` replaces its vectors by
their meet. -/
theorem step_tight {s : σ} {k : ℕ} {v : ι → σ → ℕ} {S : Finset ι} (hV : VStar s k v S)
    (IH : LIH F s k v S) {I : Finset ι} (hIS : I ⊆ S) (hI2 : 2 ≤ I.card) (hIlt : I.card < S.card)
    (htight : ∑ i ∈ I, (k - wt (v i)) + wt (meet I v) = k) : LBound F k v S := by
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i0, hi0⟩ := hIne
  -- the vectors of `I` alone
  have hsumI : ∑ i ∈ I, (k - wt (v i)) ≤ ∑ i ∈ S, (k - wt (v i)) :=
    Finset.sum_le_sum_of_subset hIS
  have hmeasI : meas s k v I < meas s k v S := by
    have := activeCount_mono s (v := v) (w := v) (S := S) (T := I)
      fun i hi t _ hw => ⟨i, hIS hi, hw⟩
    unfold meas; omega
  have hA := IH k v I hmeasI (hV.mono hIS)
  unfold LBound at hA
  have hle : (⨆ i ∈ I, rootSpace (genericPoint F σ) k (v i)) ≤ rootSpace (genericPoint F σ) k (meet I v) :=
    iSup₂_le fun i hi => rootSpace_mono (genericPoint F σ) k (meet_le v hi)
  have hEq : (⨆ i ∈ I, rootSpace (genericPoint F σ) k (v i)) = rootSpace (genericPoint F σ) k (meet I v) := by
    refine Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) ?_)
    rw [finrank_rootSpace]
    omega
  -- the family with `I` replaced by its meet
  set v' : ι → σ → ℕ := Function.update v i0 (meet I v) with hv'
  set S' : Finset ι := insert i0 (S \ I) with hS'
  have hv'0 : v' i0 = meet I v := by simp [hv']
  have hv'o : ∀ i ∈ S \ I, v' i = v i := fun i hi => by
    have : i ≠ i0 := fun h => (Finset.mem_sdiff.mp hi).2 (h ▸ hi0)
    simp [hv', this]
  have hi0SI : i0 ∉ S \ I := fun h => (Finset.mem_sdiff.mp h).2 hi0
  have hsumI1 : 1 ≤ ∑ i ∈ I, (k - wt (v i)) :=
    (show 1 ≤ k - wt (v i0) by have := hV.wt_lt i0 (hIS hi0); omega).trans
      (Finset.single_le_sum (f := fun i => k - wt (v i)) (fun _ _ => Nat.zero_le _) hi0)
  have hsum' : ∑ i ∈ S', (k - wt (v' i)) = ∑ i ∈ S, (k - wt (v i)) := by
    rw [hS', Finset.sum_insert hi0SI, hv'0,
      Finset.sum_congr rfl fun i hi => by rw [hv'o i hi]]
    rw [← Finset.sum_sdiff hIS]
    omega
  have hV' : VStar s k v' S' := by
    refine ⟨fun i hi => ?_, fun J hJ hJne => ?_, fun i hi t ht => ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hv'0]; omega
      · rw [hv'o i hi]; exact hV.wt_lt i (Finset.mem_sdiff.mp hi).1
    · by_cases hJ0 : i0 ∈ J
      · have hJ1 : (J.erase i0) ⊆ S \ I := fun i hi => by
          have h1 := Finset.mem_erase.mp hi
          rcases Finset.mem_insert.mp (hJ h1.2) with h | h
          · exact absurd h h1.1
          · exact h
        have hdisj : Disjoint (J.erase i0) I := by
          rw [Finset.disjoint_left]
          intro i hi hiI
          exact (Finset.mem_sdiff.mp (hJ1 hi)).2 hiI
        have hJ''S : (J.erase i0) ∪ I ⊆ S := Finset.union_subset (hJ1.trans Finset.sdiff_subset) hIS
        have hJ''ne : ((J.erase i0) ∪ I).Nonempty := ⟨i0, Finset.mem_union_right _ hi0⟩
        have hsumJ : ∑ i ∈ J, (k - wt (v' i)) = ∑ i ∈ (J.erase i0) ∪ I, (k - wt (v i)) := by
          rw [← Finset.add_sum_erase J _ hJ0, hv'0, Finset.sum_union hdisj,
            Finset.sum_congr rfl fun i hi => by rw [hv'o i (hJ1 hi)]]
          omega
        have hmeetJ : meet J v' ≤ meet ((J.erase i0) ∪ I) v := by
          refine le_meet hJ''ne v fun i hi => ?_
          rcases Finset.mem_union.mp hi with hi | hi
          · have := meet_le v' (Finset.mem_of_mem_erase hi)
            rwa [hv'o i (hJ1 hi)] at this
          · exact (meet_le v' hJ0).trans (hv'0 ▸ meet_le v hi)
        have h := hV.sum_add_wt_meet_le ((J.erase i0) ∪ I) hJ''S hJ''ne
        have := wt_mono hmeetJ
        omega
      · have hJS : J ⊆ S \ I := fun i hi => by
          rcases Finset.mem_insert.mp (hJ hi) with h | h
          · exact absurd (h ▸ hi) hJ0
          · exact h
        have h := hV.sum_add_wt_meet_le J (hJS.trans Finset.sdiff_subset) hJne
        rwa [Finset.sum_congr rfl fun i hi => by rw [hv'o i (hJS hi)],
          meet_congr fun i hi => hv'o i (hJS hi)]
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hv'0]; exact (meet_le v hi0 t).trans (hV.le_one _ (hIS hi0) t ht)
      · rw [hv'o i hi]; exact hV.le_one i (Finset.mem_sdiff.mp hi).1 t ht
  have hmeas' : meas s k v' S' < meas s k v S := by
    have hac : activeCount s v' S' ≤ activeCount s v S := by
      refine activeCount_mono s fun i hi t _ hw => ?_
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hv'0] at hw
        exact ⟨i, hIS hi0, fun h0 => hw (Nat.eq_zero_of_le_zero (h0 ▸ meet_le v hi0 t))⟩
      · rw [hv'o i hi] at hw; exact ⟨i, (Finset.mem_sdiff.mp hi).1, hw⟩
    have hcard : S'.card < S.card := by
      rw [hS', Finset.card_insert_of_notMem hi0SI, Finset.card_sdiff_of_subset hIS]
      omega
    unfold meas; omega
  have hB := IH k v' S' hmeas' hV'
  unfold LBound at hB ⊢
  have hsup : (⨆ i ∈ S', rootSpace (genericPoint F σ) k (v' i)) = ⨆ i ∈ S, rootSpace (genericPoint F σ) k (v i) := by
    rw [hS', Finset.iSup_insert, hv'0, ← hEq,
      show (⨆ i ∈ S \ I, rootSpace (genericPoint F σ) k (v' i)) = ⨆ i ∈ S \ I, rootSpace (genericPoint F σ) k (v i) from
        iSup_congr fun i => iSup_congr fun hi => by rw [hv'o i hi],
      ← Finset.iSup_union, Finset.union_sdiff_of_subset hIS]
  rw [← hsum', ← hsup]
  exact hB

end Lovett

section Lovett

variable {F : Type*} [Field F] {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]

omit [DecidableEq σ] [DecidableEq ι] in
/-- The bound of Lovett's induction is the linear independence of the family of shifted root
polynomials. -/
theorem lBound_iff_linearIndependent (k : ℕ) (v : ι → σ → ℕ) (S : Finset ι) :
    LBound F k v S ↔ LinearIndependent (FractionRing (MvPolynomial σ F))
      (shiftFamily S (fun i => k - wt (v i)) (fun i => rootPoly (genericPoint F σ) (v i))) := by
  rw [linearIndependent_shiftFamily_iff]
  rfl

/-- Lemma 2.5 of arXiv:1803.02523: merge a coordinate `j₀ ≠ s` that vanishes in a vector with
vanishing `s`-coordinate into `s`, by substituting `a_s` for `a_{j₀}`. -/
theorem step_merge {s : σ} {k : ℕ} {v : ι → σ → ℕ} {S : Finset ι} (hV : VStar s k v S)
    (IH : LIH F s k v S) {i₀ : ι} (hi₀ : i₀ ∈ S) (hs : v i₀ s = 0) {j₀ : σ} (hj₀s : j₀ ≠ s)
    (hj₀ : v i₀ j₀ = 0) (hact : ∃ i ∈ S, v i j₀ ≠ 0)
    (hnt : ∀ I ⊆ S, 2 ≤ I.card → I.card < S.card →
      ∑ i ∈ I, (k - wt (v i)) + wt (meet I v) ≠ k) :
    LBound F k v S := by
  have hsj : s ≠ j₀ := hj₀s.symm
  set v' : ι → σ → ℕ := fun i => mergeVec s j₀ (v i) with hv'
  have hwt : ∀ i, wt (v' i) = wt (v i) := fun i => wt_mergeVec hsj (v i)
  -- the merged family satisfies `V*(k)`
  have hmeet : ∀ I ⊆ S, I.Nonempty →
      meet I v' ≤ mergeVec s j₀ (meet I v) + Pi.single s 1 := by
    intro I hI hne t
    by_cases hts : t = s
    · rw [hts]
      obtain ⟨i, hi, he⟩ := exists_meet_eq hne v s
      have h1 : meet I v' s ≤ v i s + v i j₀ := (meet_le v' hi s).trans_eq (mergeVec_self _ _ _)
      have h2 := hV.le_one i (hI hi) j₀ hj₀s
      show meet I v' s ≤ mergeVec s j₀ (meet I v) s + (Pi.single s 1 : σ → ℕ) s
      rw [mergeVec_self, Pi.single_eq_same]
      omega
    · by_cases htj : t = j₀
      · rw [htj]
        obtain ⟨i, hi⟩ := hne
        have h1 : meet I v' j₀ ≤ 0 := (meet_le v' hi j₀).trans_eq (mergeVec_right hsj _)
        exact h1.trans (Nat.zero_le _)
      · obtain ⟨i, hi, he⟩ := exists_meet_eq hne v t
        have h1 : meet I v' t ≤ v i t :=
          (meet_le v' hi t).trans_eq (mergeVec_of_ne hts htj _)
        show meet I v' t ≤ mergeVec s j₀ (meet I v) t + (Pi.single s 1 : σ → ℕ) t
        rw [mergeVec_of_ne hts htj, Pi.single_eq_of_ne hts]
        omega
  have hmeet0 : ∀ I ⊆ S, i₀ ∈ I → meet I v' ≤ mergeVec s j₀ (meet I v) := by
    intro I hI hi t
    have hle := hmeet I hI ⟨i₀, hi⟩ t
    by_cases hts : t = s
    · rw [hts]
      have h1 : meet I v' s ≤ v i₀ s + v i₀ j₀ := (meet_le v' hi s).trans_eq (mergeVec_self _ _ _)
      rw [hs, hj₀] at h1
      exact h1.trans (Nat.zero_le _)
    · rw [Pi.add_apply, Pi.single_eq_of_ne hts] at hle
      simpa using hle
  have hV' : VStar s k v' S := by
    refine ⟨fun i hi => (hwt i).symm ▸ hV.wt_lt i hi, fun I hI hne => ?_, fun i hi t ht => ?_⟩
    · have hsum : ∑ i ∈ I, (k - wt (v' i)) = ∑ i ∈ I, (k - wt (v i)) :=
        Finset.sum_congr rfl fun i _ => by rw [hwt]
      rw [hsum]
      have h := hV.sum_add_wt_meet_le I hI hne
      by_cases h1 : I.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        rw [meet_singleton, Finset.sum_singleton, hwt]
        have := hV.wt_lt i (hI (Finset.mem_singleton_self i))
        omega
      by_cases hIS : I = S
      · have := wt_mono (hmeet0 I hI (hIS ▸ hi₀))
        rw [wt_mergeVec hsj] at this
        omega
      · have hlt : I.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hI, hIS⟩)
        have h2 : 2 ≤ I.card := by
          have := Finset.card_pos.mpr hne
          omega
        have hne' := hnt I hI h2 hlt
        have := wt_mono (hmeet I hI hne)
        rw [wt_add, wt_mergeVec hsj, wt_single] at this
        omega
    · by_cases htj : t = j₀
      · rw [htj]; simp [hv', mergeVec_right hsj]
      · simp only [hv', mergeVec_of_ne ht htj]; exact hV.le_one i hi t ht
  have hmeas : meas s k v' S < meas s k v S := by
    have hac : activeCount s v' S < activeCount s v S := by
      have hsub : (Finset.univ.filter fun j => j ≠ s ∧ ∃ i ∈ S, v' i j ≠ 0) ⊆
          (Finset.univ.filter fun j => j ≠ s ∧ ∃ i ∈ S, v i j ≠ 0).erase j₀ := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        obtain ⟨hts, i, hi, hw⟩ := ht
        have htj : t ≠ j₀ := by
          rintro rfl
          exact hw (by simp [hv', mergeVec_right hsj])
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨htj, hts, i, hi, ?_⟩
        simpa [hv', mergeVec_of_ne hts htj] using hw
      have hmem : j₀ ∈ (Finset.univ.filter fun j => j ≠ s ∧ ∃ i ∈ S, v i j ≠ 0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hj₀s, hact⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at this
      have hpos := Finset.card_pos.mpr ⟨j₀, hmem⟩
      unfold activeCount
      omega
    have hsum : ∑ i ∈ S, (k - wt (v' i)) = ∑ i ∈ S, (k - wt (v i)) :=
      Finset.sum_congr rfl fun i _ => by rw [hwt]
    unfold meas; omega
  have hB := IH k v' S hmeas hV'
  -- transfer the independence back along the substitution `a_{j₀} ↦ a_s`
  rw [lBound_iff_linearIndependent] at hB ⊢
  set A := MvPolynomial σ F
  set K := FractionRing A
  let q : (Σ i : S, Fin (k - wt (v i))) → A[X] :=
    fun c => rootPoly (MvPolynomial.X : σ → A) (v c.1) * X ^ (c.2 : ℕ)
  let φ : A →+* A := (MvPolynomial.rename (mergeMap s j₀)).toRingHom
  have hq : (fun c => (q c).map (algebraMap A K)) =
      shiftFamily S (fun i => k - wt (v i)) (fun i => rootPoly (genericPoint F σ) (v i)) := by
    funext c
    simp only [q, shiftFamily, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      map_rootPoly]
    rfl
  let e : (Σ i : S, Fin (k - wt (v i))) ≃ (Σ i : S, Fin (k - wt (v' i))) :=
    Equiv.sigmaCongrRight fun i => finCongr (by rw [hwt])
  have hq' : (fun c => ((q c).map φ).map (algebraMap A K)) =
      shiftFamily S (fun i => k - wt (v' i)) (fun i => rootPoly (genericPoint F σ) (v' i)) ∘
        e := by
    funext c
    simp only [q, shiftFamily, Function.comp_apply, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, map_rootPoly, e, Equiv.sigmaCongrRight_apply, finCongr_apply]
    congr 1
    rw [← rootPoly_comp_mergeMap hsj]
    congr 1
    funext t
    simp [φ, genericPoint, K, A]
  rw [← hq]
  refine linearIndependent_map_of_map_comp φ (algebraMap A K) (IsFractionRing.injective A K)
    (algebraMap A K) q ?_
  rw [hq']
  exact hB.comp e e.injective

end Lovett

section Lovett

variable {F : Type*} [Field F] {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]

/-- Adding one polynomial that does not vanish at a point to a space of polynomials vanishing
there raises the dimension by one. -/
theorem add_one_le_finrank_of_eval {K : Type*} [Field K] {W V : Submodule K K[X]}
    [FiniteDimensional K V] (hWV : W ≤ V) {x : K} (hW : ∀ f ∈ W, f.eval x = 0) {p : K[X]}
    (hpV : p ∈ V) (hp : p.eval x ≠ 0) : finrank K W + 1 ≤ finrank K V := by
  have : FiniteDimensional K W := Submodule.finiteDimensional_of_le hWV
  have hp0 : p ≠ 0 := fun h => hp (by simp [h])
  have hinf : W ⊓ (K ∙ p) = ⊥ := by
    rw [eq_bot_iff]
    intro f ⟨hfW, hfp⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hfp
    have h := hW _ hfW
    rw [eval_smul, smul_eq_mul] at h
    rcases mul_eq_zero.mp h with hc | hc
    · simp [hc]
    · exact absurd hc hp
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (K ∙ p)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hp0] at h
  rw [← h]
  exact Submodule.finrank_mono (sup_le hWV ((Submodule.span_singleton_le_iff_mem _ _).mpr hpV))

/-- The final steps of Lovett's induction in arXiv:1803.02523: a vector `v i₀` with
`v i₀ s = 0` that is positive on every active coordinate other than `s` contributes one new
dimension, because its root polynomial does not vanish at `a_s`. -/
theorem step_top {s : σ} {k : ℕ} {v : ι → σ → ℕ} {S : Finset ι} (hV : VStar s k v S)
    (IH : LIH F s k v S) {i₀ : ι} (hi₀ : i₀ ∈ S) (hs : v i₀ s = 0)
    (hfull : ∀ j, j ≠ s → (∃ i ∈ S, v i j ≠ 0) → v i₀ j ≠ 0) :
    LBound F k v S := by
  -- every other vector has a positive `s`-coordinate
  have hpos : ∀ i ∈ S, i ≠ i₀ → 1 ≤ v i s := by
    intro i hi hne
    by_contra h
    push Not at h
    apply hV.not_le hi hi₀ hne
    intro t
    show v i t ≤ v i₀ t
    by_cases hts : t = s
    · rw [hts]; omega
    · by_cases hvt : v i t = 0
      · rw [hvt]; exact Nat.zero_le _
      · have h1 := hV.le_one i hi t hts
        have h2 := hfull t hts ⟨i, hi, hvt⟩
        omega
  -- the root polynomial of `v i₀` does not vanish at `a_s`
  set p := rootPoly (genericPoint F σ) (v i₀)
  have hp : p.eval (genericPoint F σ s) ≠ 0 := by
    rw [eval_rootPoly]
    refine Finset.prod_ne_zero_iff.mpr fun t _ => ?_
    by_cases hts : t = s
    · rw [hts, hs, pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hts ((genericPoint_injective F) h).symm)
  have hpV : p ∈ ⨆ i ∈ S, rootSpace (genericPoint F σ) k (v i) :=
    (Submodule.mem_iSup_of_mem i₀ (Submodule.mem_iSup_of_mem hi₀
      (rootPoly_mem_rootSpace (genericPoint F σ) (hV.wt_lt i₀ hi₀))))
  unfold LBound
  have hi₀term : 1 ≤ k - wt (v i₀) := by have := hV.wt_lt i₀ hi₀; omega
  by_cases hk : wt (v i₀) + 1 < k
  · -- raise the `s`-coordinate of `v i₀` by one
    set v' : ι → σ → ℕ := Function.update v i₀ (v i₀ + Pi.single s 1) with hv'
    have hv'0 : v' i₀ = v i₀ + Pi.single s 1 := by simp [hv']
    have hv'o : ∀ i, i ≠ i₀ → v' i = v i := fun i hi => by simp [hv', hi]
    have hwt0 : wt (v' i₀) = wt (v i₀) + 1 := by rw [hv'0, wt_add, wt_single]
    have hsum1 : ∀ J : Finset ι, i₀ ∈ J →
        ∑ i ∈ J, (k - wt (v' i)) + 1 = ∑ i ∈ J, (k - wt (v i)) := by
      intro J hJ
      rw [← Finset.add_sum_erase J _ hJ, ← Finset.add_sum_erase J _ hJ, hwt0,
        Finset.sum_congr rfl fun i hi => by rw [hv'o i (Finset.ne_of_mem_erase hi)]]
      omega
    have hV' : VStar s k v' S := by
      refine ⟨fun i hi => ?_, fun J hJ hJne => ?_, fun i hi t ht => ?_⟩
      · by_cases h : i = i₀
        · rw [h, hwt0]; exact hk
        · rw [hv'o i h]; exact hV.wt_lt i hi
      · have h := hV.sum_add_wt_meet_le J hJ hJne
        by_cases hJ0 : i₀ ∈ J
        · have hle : meet J v' ≤ meet J v + Pi.single s 1 := by
            intro t
            obtain ⟨i, hi, he⟩ := exists_meet_eq hJne v t
            have h1 : meet J v' t ≤ v' i t := meet_le v' hi t
            show meet J v' t ≤ meet J v t + (Pi.single s 1 : σ → ℕ) t
            rw [he]
            by_cases h' : i = i₀
            · subst h'
              rw [hv'0] at h1
              exact h1
            · rw [hv'o i h'] at h1
              omega
          have := wt_mono hle
          rw [wt_add, wt_single] at this
          have := hsum1 J hJ0
          omega
        · rwa [Finset.sum_congr rfl fun i hi => by
              rw [hv'o i fun h' => hJ0 (h' ▸ hi)],
            meet_congr fun i hi => hv'o i fun h' => hJ0 (h' ▸ hi)]
      · by_cases h : i = i₀
        · rw [h, hv'0]
          show v i₀ t + (Pi.single s 1 : σ → ℕ) t ≤ 1
          rw [Pi.single_eq_of_ne ht, add_zero]
          exact hV.le_one i₀ hi₀ t ht
        · rw [hv'o i h]; exact hV.le_one i hi t ht
    have hmeas : meas s k v' S < meas s k v S := by
      have hac : activeCount s v' S ≤ activeCount s v S := by
        refine activeCount_mono s fun i hi t ht hw => ⟨i, hi, ?_⟩
        by_cases h : i = i₀
        · subst h
          rw [hv'0] at hw
          have h0 : (Pi.single s 1 : σ → ℕ) t = 0 := Pi.single_eq_of_ne ht 1
          simpa [h0] using hw
        · rwa [hv'o i h] at hw
      have := hsum1 S hi₀
      unfold meas; omega
    have hB := IH k v' S hmeas hV'
    unfold LBound at hB
    have hle : (⨆ i ∈ S, rootSpace (genericPoint F σ) k (v' i)) ≤ ⨆ i ∈ S, rootSpace (genericPoint F σ) k (v i) := by
      refine iSup₂_mono fun i hi => ?_
      by_cases h : i = i₀
      · rw [h, hv'0]; exact rootSpace_mono (genericPoint F σ) k le_self_add
      · rw [hv'o i h]
    have hvan : ∀ f ∈ ⨆ i ∈ S, rootSpace (genericPoint F σ) k (v' i), f.eval (genericPoint F σ s) = 0 := by
      intro f hf
      have hker : (⨆ i ∈ S, rootSpace (genericPoint F σ) k (v' i)) ≤ LinearMap.ker (Polynomial.leval (genericPoint F σ s)) := by
        refine iSup₂_le fun i hi g hg => ?_
        rw [LinearMap.mem_ker, Polynomial.leval_apply]
        refine eval_eq_zero_of_mem_rootSpace (genericPoint F σ) ?_ hg
        by_cases h : i = i₀
        · rw [h, hv'0]
          show 1 ≤ v i₀ s + (Pi.single s 1 : σ → ℕ) s
          rw [Pi.single_eq_same]; omega
        · rw [hv'o i h]; exact hpos i hi h
      exact (LinearMap.mem_ker.mp (hker hf))
    have := add_one_le_finrank_of_eval hle hvan hpV hp
    have := hsum1 S hi₀
    omega
  · -- the final step: `v i₀` has weight `k - 1`; remove it
    have hmeas : meas s k v (S.erase i₀) < meas s k v S := by
      have hac : activeCount s v (S.erase i₀) ≤ activeCount s v S :=
        activeCount_mono s fun i hi t _ hw => ⟨i, Finset.mem_of_mem_erase hi, hw⟩
      have hsum := Finset.add_sum_erase S (fun i => k - wt (v i)) hi₀
      have hcard := Finset.card_erase_of_mem hi₀
      have := Finset.card_pos.mpr ⟨i₀, hi₀⟩
      unfold meas; omega
    have hB := IH k v (S.erase i₀) hmeas (hV.mono (Finset.erase_subset _ _))
    unfold LBound at hB
    have hle : (⨆ i ∈ S.erase i₀, rootSpace (genericPoint F σ) k (v i)) ≤ ⨆ i ∈ S, rootSpace (genericPoint F σ) k (v i) :=
      iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.mem_of_mem_erase hi) le_rfl
    have hvan : ∀ f ∈ ⨆ i ∈ S.erase i₀, rootSpace (genericPoint F σ) k (v i), f.eval (genericPoint F σ s) = 0 := by
      intro f hf
      have hker : (⨆ i ∈ S.erase i₀, rootSpace (genericPoint F σ) k (v i)) ≤
          LinearMap.ker (Polynomial.leval (genericPoint F σ s)) := by
        refine iSup₂_le fun i hi g hg => ?_
        rw [LinearMap.mem_ker, Polynomial.leval_apply]
        exact eval_eq_zero_of_mem_rootSpace (genericPoint F σ)
          (hpos i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)) hg
      exact (LinearMap.mem_ker.mp (hker hf))
    have := add_one_le_finrank_of_eval hle hvan hpV hp
    have hsum := Finset.add_sum_erase S (fun i => k - wt (v i)) hi₀
    have : k - wt (v i₀) = 1 := by omega
    omega

/-- Lovett's induction (Section 2 of arXiv:1803.02523), in dimension form. -/
theorem lBound_of_vStar (s : σ) : ∀ (N k : ℕ) (v : ι → σ → ℕ) (S : Finset ι),
    meas s k v S ≤ N → VStar s k v S → LBound F k v S := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro k v S hN hV
    have IH : LIH F s k v S := fun k' v' S' h hV' =>
      ih _ (lt_of_lt_of_le h hN) k' v' S' le_rfl hV'
    by_cases hS : S = ∅
    · subst hS; simp [LBound]
    have hS' : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    by_cases hc : ∃ j, ∀ i ∈ S, 1 ≤ v i j
    · obtain ⟨j, hj⟩ := hc
      exact step_common hV IH hS' hj
    push Not at hc
    by_cases ht : ∃ I ⊆ S, 2 ≤ I.card ∧ I.card < S.card ∧
        ∑ i ∈ I, (k - wt (v i)) + wt (meet I v) = k
    · obtain ⟨I, hIS, h2, hlt, htight⟩ := ht
      exact step_tight hV IH hIS h2 hlt htight
    push Not at ht
    obtain ⟨i₀, hi₀, hs⟩ := hc s
    have hs0 : v i₀ s = 0 := by omega
    by_cases hm : ∃ j, j ≠ s ∧ v i₀ j = 0 ∧ ∃ i ∈ S, v i j ≠ 0
    · obtain ⟨j₀, hj₀s, hj₀, hact⟩ := hm
      exact step_merge hV IH hi₀ hs0 hj₀s hj₀ hact ht
    · push Not at hm
      exact step_top hV IH hi₀ hs0 fun j hj ⟨i, hi, hvi⟩ h0 => hvi (hm j hj h0 i hi)

end Lovett

section Lovett

variable {F : Type*} [Field F] {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]

/-- Theorem 1.7 of arXiv:1803.02523 in dimension form. Let `a_j` (`j ∈ σ`) be the variables of
`K = F(a_j : j ∈ σ)`, and let the multiplicity vectors `v i` (`i ∈ S`) satisfy Lovett's property
`V*(k)` with distinguished coordinate `s`. Then the spaces `M_k(v i)` of the multiples of degree
less than `k` of the root polynomials `∏ j, (X - a_j) ^ (v i j)` form a direct sum: their sum
has dimension `∑ i ∈ S, (k - |v i|)`. -/
theorem finrank_iSup_rootSpace_of_vStar {s : σ} {k : ℕ} {v : ι → σ → ℕ} {S : Finset ι}
    (hV : VStar s k v S) :
    finrank (FractionRing (MvPolynomial σ F)) ↥(⨆ i ∈ S, rootSpace (genericPoint F σ) k (v i)) =
      ∑ i ∈ S, (k - wt (v i)) :=
  le_antisymm (finrank_iSup_rootSpace_le _ k v S) (lBound_of_vStar s _ k v S le_rfl hV)

/-- Theorem 1.7 of arXiv:1803.02523 (Lovett's form of the GM-MDS theorem), over an arbitrary
field. Let `a_j` (`j ∈ σ`) be the variables of `K = F(a_j : j ∈ σ)`, and let the multiplicity
vectors `v i` (`i ∈ S`) satisfy Lovett's property `V*(k)` with distinguished coordinate `s`. Then
the polynomials `(∏ j, (X - a_j) ^ (v i j)) * X ^ e`, for `i ∈ S` and `e < k - |v i|`, are
linearly independent over `K`. -/
theorem linearIndependent_shiftFamily_of_vStar {s : σ} {k : ℕ} {v : ι → σ → ℕ} {S : Finset ι}
    (hV : VStar s k v S) :
    LinearIndependent (FractionRing (MvPolynomial σ F))
      (shiftFamily S (fun i => k - wt (v i)) (fun i => rootPoly (genericPoint F σ) (v i))) :=
  (lBound_iff_linearIndependent k v S).mp (lBound_of_vStar s _ k v S le_rfl hV)

end Lovett

end OpenTanuki.Coding
