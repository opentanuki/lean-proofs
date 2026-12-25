import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The combinatorics of order-`ℓ` generic zero patterns: the equivalence of conditions (b) and
(c) in Lemma 2.8 of J. Brakensiek, S. Gopi and V. Makam, "Generic Reed-Solomon codes achieve
list-decoding capacity", arXiv:2206.05256v4.

Let `A i` (`i ∈ S`, a finite index set) be finite sets, and for `P ⊆ S` write
`A_P = ⋂ i ∈ P, A i`. A partition of `S` is a finite set of nonempty, pairwise disjoint subsets
whose union is `S`. Let `k` and `d ≤ k` be natural numbers, and suppose that every `A i` has at
most `k` elements. Lemma 2.8 compares two conditions:
- (b) there are multiplicities `δ i ≥ 0` with `∑ i ∈ S, δ i = k - d` and
  `|A_I| ≤ k - ∑ i ∈ I, δ i` for every nonempty `I ⊆ S`;
- (c) for every partition `P₁, …, P_s` of `S`, `∑ t, |A_{P_t}| ≤ (s - 1) k + d`.
They are equivalent. This module formalizes only this equivalence of (b) and (c). Condition (a)
of the lemma, that the sets form a generic zero pattern, is not formalized, nor is Proposition 2.4
of the paper. Under its hypothesis `n ≥ k`, that proposition says that (b) holds exactly when
copies of the `A i` and `d` empty sets form an order-`ℓ` generic zero pattern for `k × n`
matrices.

The implication from (b) to (c) is a direct sum. The converse is a careful induction on `|S|`.
Pad the sets until some partition with at least two parts is tight, recurse on each part `P`
with the sets `A j \ A_P` and the number `k - |A_P|`, and combine the multiplicities. Here the
padding adds fresh elements, each to a single set, so it never changes an intersection over two
or more indices. This replaces the pigeonhole argument of the paper and needs no assumption
`n ≥ k` on the ground set. -/

namespace OpenTanuki.Coding

/-! ## Intersections over index sets, and partitions -/

section Inter

variable {α ι : Type*} [DecidableEq α]

/-- The intersection `A_P = ⋂ i ∈ P, A i` of a family of finite sets over a nonempty finite index
set `P`, and `∅` when `P` is empty. -/
def inter (A : ι → Finset α) (P : Finset ι) : Finset α :=
  (P.biUnion A).filter fun x => ∀ i ∈ P, x ∈ A i

theorem mem_inter {A : ι → Finset α} {P : Finset ι} (hP : P.Nonempty) {x : α} :
    x ∈ inter A P ↔ ∀ i ∈ P, x ∈ A i := by
  simp only [inter, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨i, hi⟩ := hP
    exact ⟨⟨i, hi, h i hi⟩, h⟩

theorem inter_subset {A : ι → Finset α} {P : Finset ι} {i : ι} (hi : i ∈ P) :
    inter A P ⊆ A i := fun _ hx => (mem_inter ⟨i, hi⟩).mp hx i hi

theorem inter_singleton (A : ι → Finset α) (i : ι) : inter A {i} = A i := by
  ext x
  rw [mem_inter (Finset.singleton_nonempty i)]
  simp

theorem inter_anti {A : ι → Finset α} {P Q : Finset ι} (hP : P.Nonempty) (h : P ⊆ Q) :
    inter A Q ⊆ inter A P := fun _ hx =>
  (mem_inter hP).mpr fun i hi => (mem_inter (hP.mono h)).mp hx i (h hi)

theorem inter_mono {A B : ι → Finset α} {P : Finset ι} (h : ∀ i ∈ P, A i ⊆ B i) :
    inter A P ⊆ inter B P := by
  intro x hx
  rcases P.eq_empty_or_nonempty with hP | hP
  · simp [inter, hP] at hx
  · exact (mem_inter hP).mpr fun i hi => h i hi ((mem_inter hP).mp hx i hi)

theorem inter_congr {A B : ι → Finset α} {P : Finset ι} (h : ∀ i ∈ P, A i = B i) :
    inter A P = inter B P :=
  Finset.Subset.antisymm (inter_mono fun i hi => (h i hi).le)
    (inter_mono fun i hi => (h i hi).ge)

theorem card_inter_le {A : ι → Finset α} {P : Finset ι} {i : ι} (hi : i ∈ P) :
    (inter A P).card ≤ (A i).card :=
  Finset.card_le_card (inter_subset hi)

end Inter

section Partition

variable {ι : Type*} [DecidableEq ι]

/-- A partition of a finite set `S`: a finite set of nonempty, pairwise disjoint subsets whose
union is `S`. -/
structure IsPartition (S : Finset ι) (Ps : Finset (Finset ι)) : Prop where
  nonempty : ∀ P ∈ Ps, P.Nonempty
  disjoint : ∀ P ∈ Ps, ∀ Q ∈ Ps, P ≠ Q → Disjoint P Q
  biUnion_eq : Ps.biUnion id = S

namespace IsPartition

variable {S : Finset ι} {Ps : Finset (Finset ι)}

theorem subset (h : IsPartition S Ps) {P : Finset ι} (hP : P ∈ Ps) : P ⊆ S := by
  rw [← h.biUnion_eq]
  exact Finset.subset_biUnion_of_mem id hP

theorem exists_mem (h : IsPartition S Ps) {i : ι} (hi : i ∈ S) : ∃ P ∈ Ps, i ∈ P := by
  rw [← h.biUnion_eq, Finset.mem_biUnion] at hi
  exact hi

theorem eq_of_mem (h : IsPartition S Ps) {P Q : Finset ι} (hP : P ∈ Ps) (hQ : Q ∈ Ps) {i : ι}
    (hiP : i ∈ P) (hiQ : i ∈ Q) : P = Q := by
  by_contra hne
  exact Finset.disjoint_left.mp (h.disjoint P hP Q hQ hne) hiP hiQ

theorem sum_eq {M : Type*} [AddCommMonoid M] (h : IsPartition S Ps) (f : ι → M) :
    ∑ i ∈ S, f i = ∑ P ∈ Ps, ∑ i ∈ P, f i := by
  rw [← h.biUnion_eq, Finset.sum_biUnion]
  · rfl
  · intro P hP Q hQ hne
    exact h.disjoint P hP Q hQ hne

theorem card_lt (h : IsPartition S Ps) (h2 : 2 ≤ Ps.card) {P : Finset ι} (hP : P ∈ Ps) :
    P.card < S.card := by
  obtain ⟨Q, hQ, hQP⟩ : ∃ Q ∈ Ps, Q ≠ P := by
    by_contra hcon
    push Not at hcon
    have : Ps ⊆ {P} := fun Q hQ => Finset.mem_singleton.mpr (hcon Q hQ)
    have := Finset.card_le_card this
    simp at this
    omega
  obtain ⟨j, hj⟩ := h.nonempty Q hQ
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.subset hP, fun hPS => ?_⟩)
  have hjP : j ∈ P := hPS ▸ h.subset hQ hj
  exact hQP (h.eq_of_mem hQ hP hj hjP)

/-- The discrete partition into singletons. -/
theorem discrete (S : Finset ι) : IsPartition S (S.image fun i => {i}) where
  nonempty P hP := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP
    exact Finset.singleton_nonempty i
  disjoint P hP Q hQ hne := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hQ
    rw [Finset.disjoint_singleton]
    exact fun h => hne (by rw [h])
  biUnion_eq := by
    ext x
    simp

theorem card_discrete (S : Finset ι) : (S.image fun i => ({i} : Finset ι)).card = S.card :=
  Finset.card_image_of_injective _ Finset.singleton_injective

theorem sum_discrete {M : Type*} [AddCommMonoid M] (S : Finset ι) (f : Finset ι → M) :
    ∑ P ∈ S.image (fun i => ({i} : Finset ι)), f P = ∑ i ∈ S, f {i} :=
  Finset.sum_image fun _ _ _ _ h => Finset.singleton_injective h

/-- The partition with the single part `S`. -/
theorem single (hS : S.Nonempty) : IsPartition S {S} where
  nonempty P hP := (Finset.mem_singleton.mp hP) ▸ hS
  disjoint P hP Q hQ hne := absurd ((Finset.mem_singleton.mp hP).trans
    (Finset.mem_singleton.mp hQ).symm) hne
  biUnion_eq := by simp

/-- Refining one part `P` of a partition by a partition `Qs` of `P`. -/
theorem refine (h : IsPartition S Ps) {P : Finset ι} (hP : P ∈ Ps) {Qs : Finset (Finset ι)}
    (hQ : IsPartition P Qs) : IsPartition S (Ps.erase P ∪ Qs) where
  nonempty R hR := by
    rcases Finset.mem_union.mp hR with hR | hR
    · exact h.nonempty R (Finset.mem_of_mem_erase hR)
    · exact hQ.nonempty R hR
  disjoint R hR T hT hne := by
    have key : ∀ R ∈ Ps.erase P, ∀ T ∈ Qs, Disjoint R T := fun R hR T hT =>
      (h.disjoint R (Finset.mem_of_mem_erase hR) P hP (Finset.ne_of_mem_erase hR)).mono_right
        (hQ.subset hT)
    rcases Finset.mem_union.mp hR with hR | hR <;> rcases Finset.mem_union.mp hT with hT | hT
    · exact h.disjoint R (Finset.mem_of_mem_erase hR) T (Finset.mem_of_mem_erase hT) hne
    · exact key R hR T hT
    · exact (key T hT R hR).symm
    · exact hQ.disjoint R hR T hT hne
  biUnion_eq := by
    rw [← h.biUnion_eq]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase, id]
    constructor
    · rintro ⟨R, hR, hx⟩
      rcases hR with ⟨-, hR⟩ | hR
      · exact ⟨R, hR, hx⟩
      · exact ⟨P, hP, hQ.subset hR hx⟩
    · rintro ⟨R, hR, hx⟩
      by_cases hRP : R = P
      · subst hRP
        obtain ⟨T, hT, hxT⟩ := hQ.exists_mem hx
        exact ⟨T, Or.inr hT, hxT⟩
      · exact ⟨R, Or.inl ⟨hRP, hR⟩, hx⟩

theorem disjoint_refine (h : IsPartition S Ps) {P : Finset ι} (hP : P ∈ Ps)
    {Qs : Finset (Finset ι)} (hQ : IsPartition P Qs) : Disjoint (Ps.erase P) Qs := by
  rw [Finset.disjoint_left]
  intro R hR hRQ
  obtain ⟨j, hj⟩ := hQ.nonempty R hRQ
  exact Finset.ne_of_mem_erase hR
    (h.eq_of_mem (Finset.mem_of_mem_erase hR) hP hj (hQ.subset hRQ hj))

/-- Merging a nonempty set `σ` of parts of a partition into one part. -/
theorem merge (h : IsPartition S Ps) {σ : Finset (Finset ι)} (hσ : σ ⊆ Ps) (hσne : σ.Nonempty) :
    IsPartition S (insert (σ.biUnion id) (Ps \ σ)) where
  nonempty R hR := by
    rcases Finset.mem_insert.mp hR with rfl | hR
    · obtain ⟨P, hP⟩ := hσne
      obtain ⟨j, hj⟩ := h.nonempty P (hσ hP)
      exact ⟨j, Finset.mem_biUnion.mpr ⟨P, hP, hj⟩⟩
    · exact h.nonempty R (Finset.mem_sdiff.mp hR).1
  disjoint R hR T hT hne := by
    have key : ∀ T ∈ Ps \ σ, Disjoint (σ.biUnion id) T := fun T hT => by
      rw [Finset.disjoint_biUnion_left]
      intro P hP
      exact h.disjoint P (hσ hP) T (Finset.mem_sdiff.mp hT).1
        fun hPT => (Finset.mem_sdiff.mp hT).2 (hPT ▸ hP)
    rcases Finset.mem_insert.mp hR with rfl | hR <;> rcases Finset.mem_insert.mp hT with rfl | hT
    · exact absurd rfl hne
    · exact key T hT
    · exact (key R hR).symm
    · exact h.disjoint R (Finset.mem_sdiff.mp hR).1 T (Finset.mem_sdiff.mp hT).1 hne
  biUnion_eq := by
    rw [Finset.biUnion_insert, ← h.biUnion_eq]
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff, id]
    constructor
    · rintro (⟨P, hP, hx⟩ | ⟨P, ⟨hP, -⟩, hx⟩)
      · exact ⟨P, hσ hP, hx⟩
      · exact ⟨P, hP, hx⟩
    · rintro ⟨P, hP, hx⟩
      by_cases hPσ : P ∈ σ
      · exact Or.inl ⟨P, hPσ, hx⟩
      · exact Or.inr ⟨P, ⟨hP, hPσ⟩, hx⟩

theorem biUnion_notMem_sdiff (h : IsPartition S Ps) {σ : Finset (Finset ι)} (hσ : σ ⊆ Ps)
    (hσne : σ.Nonempty) : σ.biUnion id ∉ Ps \ σ := by
  intro hmem
  obtain ⟨P, hP⟩ := hσne
  obtain ⟨j, hj⟩ := h.nonempty P (hσ hP)
  have h1 : j ∈ σ.biUnion id := Finset.mem_biUnion.mpr ⟨P, hP, hj⟩
  have := h.eq_of_mem (Finset.mem_sdiff.mp hmem).1 (hσ hP) h1 hj
  exact (Finset.mem_sdiff.mp hmem).2 (this ▸ hP)

end IsPartition

end Partition

section Lemma28

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Condition (c) of Lemma 2.8 of arXiv:2206.05256v4, written without subtraction: for every
partition `Ps` of `S`, `∑ P ∈ Ps, |A_P| ≤ (|Ps| - 1) k + d`. -/
def PartitionBound (S : Finset ι) (A : ι → Finset α) (k d : ℕ) : Prop :=
  ∀ Ps, IsPartition S Ps → ∑ P ∈ Ps, (inter A P).card + k ≤ Ps.card * k + d

/-- Condition (b) of Lemma 2.8 of arXiv:2206.05256v4: the multiplicities `δ i` add up to `k - d`
and `|A_I| + ∑ i ∈ I, δ i ≤ k` for every nonempty `I ⊆ S`. -/
def DeltaBound (S : Finset ι) (A : ι → Finset α) (k d : ℕ) (δ : ι → ℕ) : Prop :=
  ∑ i ∈ S, δ i + d = k ∧ ∀ I ⊆ S, I.Nonempty → (inter A I).card + ∑ i ∈ I, δ i ≤ k

/-- Adding an element `x` that lies in none of the sets to one set `A i` changes only the
intersection over `{i}`. -/
theorem inter_update_insert {S : Finset ι} {A : ι → Finset α} {i : ι} {x : α}
    (hx : ∀ j ∈ S, x ∉ A j) {P : Finset ι} (hPS : P ⊆ S) (hP : P.Nonempty) (hPi : P ≠ {i}) :
    inter (Function.update A i (insert x (A i))) P = inter A P := by
  by_cases hiP : i ∈ P
  · obtain ⟨j, hjP, hji⟩ : ∃ j ∈ P, j ≠ i := by
      by_contra hcon
      push Not at hcon
      exact hPi (Finset.eq_singleton_iff_unique_mem.mpr ⟨hiP, hcon⟩)
    ext y
    rw [mem_inter hP, mem_inter hP]
    by_cases hy : y = x
    · subst hy
      constructor
      · intro h
        have := h j hjP
        rw [Function.update_of_ne hji] at this
        exact absurd this (hx j (hPS hjP))
      · intro h
        exact absurd (h j hjP) (hx j (hPS hjP))
    · refine forall₂_congr fun l _ => ?_
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self, Finset.mem_insert]
        simp [hy]
      · rw [Function.update_of_ne hl]
  · exact inter_congr fun j hj => Function.update_of_ne (fun h => hiP (by rw [← h]; exact hj)) _ _

theorem sum_inter_update_insert {S : Finset ι} {Ps : Finset (Finset ι)} (hPs : IsPartition S Ps)
    {A : ι → Finset α} {i : ι} (hi : i ∈ S) {x : α} (hx : ∀ j ∈ S, x ∉ A j) :
    ∑ P ∈ Ps, (inter (Function.update A i (insert x (A i))) P).card =
      ∑ P ∈ Ps, (inter A P).card + if ({i} : Finset ι) ∈ Ps then 1 else 0 := by
  have h : ∀ P ∈ Ps, (inter (Function.update A i (insert x (A i))) P).card =
      (inter A P).card + if P = {i} then 1 else 0 := by
    intro P hP
    by_cases hPi : P = {i}
    · subst hPi
      rw [inter_singleton, inter_singleton, Function.update_self,
        Finset.card_insert_of_notMem (hx i hi)]
      simp
    · rw [inter_update_insert hx (hPs.subset hP) (hPs.nonempty P hP) hPi]
      simp [hPi]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq']

/-- The padding step in the proof of Lemma 2.8 of arXiv:2206.05256v4, with fresh elements: the
sets can be enlarged, keeping condition (c) and sizes at most `k`, until some partition with at
least two parts is tight. -/
theorem exists_pad [Infinite α] {S : Finset ι} (hS2 : 2 ≤ S.card) {k d : ℕ} (hd : d ≤ k) :
    ∀ (n : ℕ) (A : ι → Finset α), ∑ i ∈ S, (k - (A i).card) ≤ n →
      (∀ i ∈ S, (A i).card ≤ k) → PartitionBound S A k d →
      ∃ A' : ι → Finset α, (∀ i ∈ S, A i ⊆ A' i) ∧ (∀ i ∈ S, (A' i).card ≤ k) ∧
        PartitionBound S A' k d ∧ ∃ Ps, IsPartition S Ps ∧ 2 ≤ Ps.card ∧
          ∑ P ∈ Ps, (inter A' P).card + k = Ps.card * k + d := by
  intro n
  induction n with
  | zero =>
    intro A hn hA hc
    refine ⟨A, fun i _ => le_rfl, hA, hc, S.image (fun i => {i}), IsPartition.discrete S, ?_, ?_⟩
    · rw [IsPartition.card_discrete]; exact hS2
    · have hfull : ∀ i ∈ S, (A i).card = k := fun i hi => by
        have := (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hn)) i hi
        have := hA i hi
        omega
      have h := hc _ (IsPartition.discrete S)
      rw [IsPartition.sum_discrete, IsPartition.card_discrete] at h ⊢
      simp only [inter_singleton] at h ⊢
      rw [Finset.sum_const_nat hfull] at h ⊢
      omega
  | succ n ih =>
    intro A hn hA hc
    by_cases htight : ∃ Ps, IsPartition S Ps ∧ 2 ≤ Ps.card ∧
        ∑ P ∈ Ps, (inter A P).card + k = Ps.card * k + d
    · exact ⟨A, fun i _ => le_rfl, hA, hc, htight⟩
    push Not at htight
    by_cases hfull : ∀ i ∈ S, (A i).card = k
    · exfalso
      have h := hc _ (IsPartition.discrete S)
      have h2 := htight _ (IsPartition.discrete S)
      rw [IsPartition.card_discrete] at h h2
      rw [IsPartition.sum_discrete] at h h2
      simp only [inter_singleton] at h h2
      rw [Finset.sum_const_nat hfull] at h h2
      exact h2 hS2 (by omega)
    push Not at hfull
    obtain ⟨i, hi, hik⟩ := hfull
    have hik' : (A i).card < k := lt_of_le_of_ne (hA i hi) hik
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (S.biUnion A)
    have hx' : ∀ j ∈ S, x ∉ A j := fun j hj hxj => hx (Finset.mem_biUnion.mpr ⟨j, hj, hxj⟩)
    set A' := Function.update A i (insert x (A i)) with hA'
    have hA'i : (A' i).card = (A i).card + 1 := by
      rw [hA', Function.update_self, Finset.card_insert_of_notMem (hx' i hi)]
    have hA'o : ∀ j, j ≠ i → A' j = A j := fun j hj => Function.update_of_ne hj _ _
    have hsub : ∀ j ∈ S, A j ⊆ A' j := fun j _ => by
      by_cases hj : j = i
      · subst hj; rw [hA', Function.update_self]; exact Finset.subset_insert _ _
      · rw [hA'o j hj]
    have hmeas : ∑ j ∈ S, (k - (A' j).card) ≤ n := by
      have h1 := Finset.add_sum_erase S (fun j => k - (A j).card) hi
      have h2 := Finset.add_sum_erase S (fun j => k - (A' j).card) hi
      have h3 : ∑ j ∈ S.erase i, (k - (A' j).card) = ∑ j ∈ S.erase i, (k - (A j).card) :=
        Finset.sum_congr rfl fun j hj => by rw [hA'o j (Finset.ne_of_mem_erase hj)]
      omega
    have hA'k : ∀ j ∈ S, (A' j).card ≤ k := fun j hj => by
      by_cases h : j = i
      · subst h; omega
      · rw [hA'o j h]; exact hA j hj
    have hc' : PartitionBound S A' k d := by
      intro Ps hPs
      rw [sum_inter_update_insert hPs hi hx']
      have h := hc Ps hPs
      split_ifs with hiPs
      · have h2 : 2 ≤ Ps.card := by
          by_contra hlt
          have hle : Ps ⊆ {{i}} := by
            intro Q hQ
            by_contra hQi
            have : ({{i}, Q} : Finset (Finset ι)) ⊆ Ps := by
              intro R hR
              rcases Finset.mem_insert.mp hR with rfl | hR
              · exact hiPs
              · rw [Finset.mem_singleton.mp hR]; exact hQ
            have := Finset.card_le_card this
            rw [Finset.card_pair (fun h => hQi (Finset.mem_singleton.mpr h.symm))] at this
            omega
          have hS : S ⊆ {i} := by
            rw [← hPs.biUnion_eq]
            intro j hj
            obtain ⟨Q, hQ, hjQ⟩ := Finset.mem_biUnion.mp hj
            rw [Finset.mem_singleton.mp (hle hQ)] at hjQ
            exact hjQ
          have := Finset.card_le_card hS
          simp at this
          omega
        have h3 := htight Ps hPs h2
        omega
      · omega
    obtain ⟨A'', hsub', hk'', hc'', htight''⟩ := ih A' hmeas hA'k hc'
    exact ⟨A'', fun j hj => (hsub j hj).trans (hsub' j hj), hk'', hc'', htight''⟩

end Lemma28

section Lemma28

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
theorem inter_sdiff_inter {A : ι → Finset α} {P q : Finset ι} (hq : q.Nonempty) :
    inter (fun j => A j \ inter A P) q = inter A q \ inter A P := by
  ext y
  rw [mem_inter hq, Finset.mem_sdiff, mem_inter hq]
  simp only [Finset.mem_sdiff]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := hq
    exact ⟨fun l hl => (h l hl).1, (h j hj).2⟩
  · rintro ⟨h1, h2⟩ l hl
    exact ⟨h1 l hl, h2⟩

omit [DecidableEq ι] in
theorem card_inter_sdiff_inter {A : ι → Finset α} {P q : Finset ι} (hq : q.Nonempty)
    (hqP : q ⊆ P) :
    (inter (fun j => A j \ inter A P) q).card = (inter A q).card - (inter A P).card := by
  rw [inter_sdiff_inter hq, Finset.card_sdiff_of_subset (inter_anti hq hqP)]

omit [DecidableEq ι] in
theorem sum_sub_const {s : Finset (Finset ι)} {f : Finset ι → ℕ} {c : ℕ} (h : ∀ x ∈ s, c ≤ f x) :
    ∑ x ∈ s, (f x - c) + s.card * c = ∑ x ∈ s, f x := by
  rw [← Finset.sum_const_nat (fun (_ : Finset ι) _ => rfl), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (h x hx)

omit [DecidableEq ι] in
theorem sum_const_sub {s : Finset (Finset ι)} {f : Finset ι → ℕ} {c : ℕ} (h : ∀ x ∈ s, f x ≤ c) :
    ∑ x ∈ s, (c - f x) + ∑ x ∈ s, f x = s.card * c := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_const_nat (fun (_ : Finset ι) _ => rfl)]
  exact Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (h x hx)

/-- Lemma 2.8 of arXiv:2206.05256v4, the implication from (c) to (b), over any infinite ground
type. Let `A i` (for `i` in a nonempty finite set `S`) be finite sets of size at most `k`, and let
`d ≤ k`. Suppose that `∑ P ∈ Ps, |A_P| ≤ (|Ps| - 1) k + d` for every partition `Ps` of `S`, where
`A_P = ⋂ i ∈ P, A i`. Then there are multiplicities `δ i` with `∑ i ∈ S, δ i = k - d` and
`|A_I| + ∑ i ∈ I, δ i ≤ k` for every nonempty `I ⊆ S`. -/
theorem exists_deltaBound_of_partitionBound_infinite [Infinite α] (n : ℕ) :
    ∀ (S : Finset ι), S.card ≤ n → S.Nonempty →
      ∀ (A : ι → Finset α) (k d : ℕ), d ≤ k → (∀ i ∈ S, (A i).card ≤ k) →
        PartitionBound S A k d → ∃ δ : ι → ℕ, DeltaBound S A k d δ := by
  induction n with
  | zero =>
    intro S hS hne
    exact absurd (Finset.card_pos.mpr hne) (by omega)
  | succ n ih =>
  intro S hSn hne A k d hd hA hc
  by_cases h1 : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    have h := hc {{i}} (IsPartition.single (Finset.singleton_nonempty i))
    simp only [Finset.sum_singleton, inter_singleton, Finset.card_singleton, one_mul] at h
    refine ⟨fun _ => k - d, ?_, ?_⟩
    · simp only [Finset.sum_singleton]; omega
    · intro I hI hIne
      have hIi : I = {i} := by
        obtain ⟨j, hj⟩ := hIne
        have hji := Finset.mem_singleton.mp (hI hj)
        exact Finset.Subset.antisymm hI (Finset.singleton_subset_iff.mpr (hji ▸ hj))
      subst hIi
      simp only [inter_singleton, Finset.sum_singleton]
      omega
  have hS2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hne; omega
  obtain ⟨A', hAA', hA'k, hc', Ps, hPs, hPs2, htight⟩ := exists_pad hS2 hd _ A le_rfl hA hc
  have hPk : ∀ P ∈ Ps, (inter A' P).card ≤ k := fun P hP => by
    obtain ⟨j0, hj0⟩ := hPs.nonempty P hP
    exact (card_inter_le hj0).trans (hA'k j0 (hPs.subset hP hj0))
  -- the recursion on each part
  have hIH : ∀ P ∈ Ps, ∃ δ : ι → ℕ,
      DeltaBound P (fun j => A' j \ inter A' P) (k - (inter A' P).card) 0 δ := by
    intro P hP
    have hPS := hPs.subset hP
    have hcard : P.card ≤ n := by have := hPs.card_lt hPs2 hP; omega
    refine ih P hcard (hPs.nonempty P hP) _ _ 0 (Nat.zero_le _) ?_ ?_
    · intro j hj
      show (A' j \ inter A' P).card ≤ k - (inter A' P).card
      rw [Finset.card_sdiff_of_subset (inter_subset hj)]
      have := hA'k j (hPS hj)
      omega
    · intro Qs hQs
      have hR := hPs.refine hP hQs
      have hdisj := hPs.disjoint_refine hP hQs
      have h := hc' _ hR
      rw [Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj,
        Finset.card_erase_of_mem hP] at h
      have ht := htight
      rw [← Finset.add_sum_erase Ps _ hP] at ht
      have hq : ∀ q ∈ Qs, (inter A' P).card ≤ (inter A' q).card := fun q hq =>
        Finset.card_le_card (inter_anti (hQs.nonempty q hq) (hQs.subset hq))
      have hsumB := sum_sub_const hq
      rw [Finset.sum_congr rfl fun q hq => card_inter_sdiff_inter (hQs.nonempty q hq)
        (hQs.subset hq)]
      have hQne : 1 ≤ Qs.card := by
        obtain ⟨j, hj⟩ := hPs.nonempty P hP
        obtain ⟨q, hq, -⟩ := hQs.exists_mem hj
        exact Finset.card_pos.mpr ⟨q, hq⟩
      have hN : 1 ≤ Ps.card := by omega
      have e1 : (Ps.card - 1 + Qs.card) * k = (Ps.card - 1) * k + Qs.card * k := by ring
      have e2 : Ps.card * k = (Ps.card - 1) * k + k := by
        conv_lhs => rw [show Ps.card = Ps.card - 1 + 1 by omega]
        ring
      have e3 : Qs.card * (k - (inter A' P).card) = Qs.card * k - Qs.card * (inter A' P).card :=
        Nat.mul_sub _ _ _
      have e4 : Qs.card * (inter A' P).card ≤ Qs.card * k :=
        Nat.mul_le_mul_left _ (hPk P hP)
      have := hPk P hP
      omega
  choose! δP hδP using hIH
  set δ : ι → ℕ := fun j => ∑ P ∈ Ps, if j ∈ P then δP P j else 0 with hδ
  have hsumδ : ∀ I : Finset ι, ∑ j ∈ I, δ j = ∑ P ∈ Ps, ∑ j ∈ I ∩ P, δP P j := by
    intro I
    rw [hδ, Finset.sum_comm]
    exact Finset.sum_congr rfl fun P _ => Finset.sum_ite_mem I P (δP P)
  refine ⟨δ, ?_, ?_⟩
  · rw [hsumδ S]
    have hparts : ∀ P ∈ Ps, ∑ j ∈ S ∩ P, δP P j = k - (inter A' P).card := fun P hP => by
      rw [Finset.inter_eq_right.mpr (hPs.subset hP)]
      have := (hδP P hP).1
      omega
    rw [Finset.sum_congr rfl hparts]
    have := sum_const_sub hPk
    have e2 : Ps.card * k = (Ps.card - 1) * k + k := by
      conv_lhs => rw [show Ps.card = Ps.card - 1 + 1 by omega]
      ring
    omega
  · intro I hI hIne
    set σ := Ps.filter fun P => (I ∩ P).Nonempty with hσdef
    have hσ : σ ⊆ Ps := Finset.filter_subset _ _
    have hσne : σ.Nonempty := by
      obtain ⟨j, hj⟩ := hIne
      obtain ⟨P, hP, hjP⟩ := hPs.exists_mem (hI hj)
      exact ⟨P, Finset.mem_filter.mpr ⟨hP, j, Finset.mem_inter.mpr ⟨hj, hjP⟩⟩⟩
    have hδI : ∑ j ∈ I, δ j = ∑ P ∈ σ, ∑ j ∈ I ∩ P, δP P j := by
      rw [hsumδ I, hσdef, Finset.sum_filter_of_ne]
      intro P _ hne
      by_contra h
      apply hne
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    have hpart : ∀ P ∈ σ, (inter (fun j => A' j \ inter A' P) (I ∩ P)).card +
        ∑ j ∈ I ∩ P, δP P j ≤ k - (inter A' P).card := fun P hP =>
      (hδP P (hσ hP)).2 (I ∩ P) Finset.inter_subset_right (Finset.mem_filter.mp hP).2
    have hUne : (σ.biUnion id).Nonempty := by
      obtain ⟨P, hP⟩ := hσne
      obtain ⟨j, hj⟩ := hPs.nonempty P (hσ hP)
      exact ⟨j, Finset.mem_biUnion.mpr ⟨P, hP, hj⟩⟩
    have hcover : inter A' I ⊆ inter A' (σ.biUnion id) ∪
        σ.biUnion fun P => inter (fun j => A' j \ inter A' P) (I ∩ P) := by
      intro x hx
      rw [mem_inter hIne] at hx
      by_cases hall : ∀ P ∈ σ, x ∈ inter A' P
      · refine Finset.mem_union_left _ ((mem_inter hUne).mpr fun j hj => ?_)
        obtain ⟨P, hP, hjP⟩ := Finset.mem_biUnion.mp hj
        exact inter_subset hjP (hall P hP)
      · push Not at hall
        obtain ⟨P, hP, hxP⟩ := hall
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P, hP, ?_⟩)
        rw [mem_inter (Finset.mem_filter.mp hP).2]
        intro j hj
        exact Finset.mem_sdiff.mpr ⟨hx j (Finset.mem_inter.mp hj).1, hxP⟩
    have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have hcard2 := Finset.card_biUnion_le (s := σ)
      (t := fun P => inter (fun j => A' j \ inter A' P) (I ∩ P))
    have hnot := hPs.biUnion_notMem_sdiff hσ hσne
    have h := hc' _ (hPs.merge hσ hσne)
    rw [Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot,
      Finset.card_sdiff_of_subset hσ] at h
    have ht := htight
    rw [← Finset.sum_sdiff hσ] at ht
    have hσk := sum_const_sub fun P hP => hPk P (hσ hP)
    have hparts := Finset.sum_le_sum hpart
    rw [Finset.sum_add_distrib] at hparts
    have hmono : (inter A I).card ≤ (inter A' I).card :=
      Finset.card_le_card (inter_mono fun j hj => hAA' j (hI hj))
    have hmN : σ.card ≤ Ps.card := Finset.card_le_card hσ
    have e1 : (Ps.card - σ.card + 1) * k = (Ps.card - σ.card) * k + k := by ring
    have e2 : Ps.card * k = (Ps.card - σ.card) * k + σ.card * k := by
      conv_lhs => rw [show Ps.card = Ps.card - σ.card + σ.card by omega]
      ring
    rw [hδI]
    omega

end Lemma28

section Lemma28

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
theorem inter_map {β : Type*} [DecidableEq β] (f : α ↪ β) (A : ι → Finset α) (P : Finset ι) :
    inter (fun i => (A i).map f) P = (inter A P).map f := by
  rcases P.eq_empty_or_nonempty with hP | hP
  · simp [inter, hP]
  ext y
  rw [mem_inter hP, Finset.mem_map]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp (h i hi)
    refine ⟨x, (mem_inter ⟨i, hi⟩).mpr fun j hj => ?_, rfl⟩
    obtain ⟨x', hx', hxx'⟩ := Finset.mem_map.mp (h j hj)
    rwa [f.injective hxx'] at hx'
  · rintro ⟨x, hx, rfl⟩ j hj
    exact Finset.mem_map_of_mem f ((mem_inter hP).mp hx j hj)

/-- Lemma 2.8 of arXiv:2206.05256v4, the implication from (c) to (b), for finite sets in any
type. Let `S` be a finite index set, let `A i` (for `i ∈ S`) be finite sets of size at most `k`,
and let `d ≤ k`. Suppose that `∑ P ∈ Ps, |A_P| + k ≤ |Ps| k + d` for every partition `Ps` of `S`,
where `A_P = ⋂ i ∈ P, A i`. Then there are multiplicities `δ i` with `∑ i ∈ S, δ i = k - d` and
`|A_I| + ∑ i ∈ I, δ i ≤ k` for every nonempty `I ⊆ S`. For empty `S` the hypothesis, applied to
the empty partition, gives `d = k`. -/
theorem exists_deltaBound_of_partitionBound {S : Finset ι} (A : ι → Finset α)
    {k d : ℕ} (hd : d ≤ k) (hA : ∀ i ∈ S, (A i).card ≤ k) (hc : PartitionBound S A k d) :
    ∃ δ : ι → ℕ, DeltaBound S A k d δ := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h := hc ∅ ⟨by simp, by simp, by simp⟩
    simp only [Finset.sum_empty, Finset.card_empty, zero_mul, zero_add] at h
    refine ⟨0, by simp; omega, fun I hI hIne => ?_⟩
    obtain ⟨i, hi⟩ := hIne
    exact absurd (hI hi) (Finset.notMem_empty i)
  let f : α ↪ α ⊕ ℕ := Function.Embedding.inl
  let A' : ι → Finset (α ⊕ ℕ) := fun i => (A i).map f
  have hcard : ∀ P, (inter A' P).card = (inter A P).card := fun P => by
    rw [inter_map, Finset.card_map]
  obtain ⟨δ, hδ1, hδ2⟩ := exists_deltaBound_of_partitionBound_infinite S.card S le_rfl hS A' k d hd
    (fun i hi => by rw [Finset.card_map]; exact hA i hi)
    (fun Ps hPs => by simp_rw [hcard]; exact hc Ps hPs)
  exact ⟨δ, hδ1, fun I hI hIne => hcard I ▸ hδ2 I hI hIne⟩

/-- Lemma 2.8 of arXiv:2206.05256v4, the implication from (b) to (c), for finite sets in any
type. -/
theorem partitionBound_of_deltaBound {S : Finset ι} {A : ι → Finset α} {k d : ℕ} {δ : ι → ℕ}
    (h : DeltaBound S A k d δ) : PartitionBound S A k d := by
  intro Ps hPs
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hPs0 : Ps = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro P hP
      obtain ⟨j, hj⟩ := hPs.nonempty P hP
      have := hPs.subset hP hj
      rw [hS] at this
      exact absurd this (Finset.notMem_empty j)
    have := h.1
    rw [hS, Finset.sum_empty] at this
    rw [hPs0]
    simp
    omega
  have hsum := hPs.sum_eq δ
  have hle : ∀ P ∈ Ps, (inter A P).card + ∑ i ∈ P, δ i ≤ k := fun P hP =>
    h.2 P (hPs.subset hP) (hPs.nonempty P hP)
  have h1 := Finset.sum_le_sum hle
  rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl)] at h1
  have h2 := h.1
  rw [hsum] at h2
  have hN : 1 ≤ Ps.card := by
    obtain ⟨j, hj⟩ := hS
    obtain ⟨P, hP, -⟩ := hPs.exists_mem hj
    exact Finset.card_pos.mpr ⟨P, hP⟩
  have e : Ps.card * k = (Ps.card - 1) * k + k := by
    conv_lhs => rw [show Ps.card = Ps.card - 1 + 1 by omega]
    ring
  omega

end Lemma28

end OpenTanuki.Coding
