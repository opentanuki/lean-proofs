import Catalogue.AlternatingGroupAlgebras
import OpenTanuki.Algebra.QuadraticGroupAlgebra
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

namespace AlternatingGroupAlgebras.R022153
open OpenTanuki Catalogue
open Module

/-- Nondecreasing lists of positive integers, each at least `lo`, with sum `s`, built with
`f` steps. -/
def partGen : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, s, _ => if s = 0 then [[]] else []
  | f + 1, s, lo => if s = 0 then [[]] else
      ((List.range (s + 1 - lo)).map (· + lo)).flatMap fun a => (partGen f (s - a) a).map (a :: ·)

theorem mem_partGen : ∀ (l : List ℕ) (f s lo : ℕ), l.Pairwise (· ≤ ·) → (∀ x ∈ l, 0 < x ∧ lo ≤ x) →
    l.sum = s → l.length ≤ f → l ∈ partGen f s lo
  | [], f, s, lo, _, _, hs, _ => by
    cases f <;> simp [partGen, ← hs]
  | a :: t, f, s, lo, hp, hx, hs, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    rw [List.pairwise_cons] at hp
    have ha := hx a List.mem_cons_self
    simp only [List.sum_cons] at hs
    have hs0 : s ≠ 0 := by omega
    simp only [partGen, hs0, ite_false, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨a, ⟨a - lo, by omega, by omega⟩, t, ?_, rfl⟩
    exact mem_partGen t f (s - a) a hp.2 (fun x hxt => ⟨(hx x (List.mem_cons_of_mem a hxt)).1,
      hp.1 x hxt⟩) (by omega) (by simp at hf; omega)

/-- The number of partitions of `n` is at most the number of generated lists. -/
theorem card_partition_le (n : ℕ) : Fintype.card (Nat.Partition n) ≤ (partGen n n 1).length := by
  classical
  refine le_trans ?_ (List.toFinset_card_le (partGen n n 1))
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun p => p.parts.sort) ?_ ?_
  · intro p _
    simp only [Finset.mem_coe, List.mem_toFinset]
    refine mem_partGen _ n n 1 (Multiset.pairwise_sort _ _) (fun x hx => ?_) ?_ ?_
    · have := p.parts_pos ((Multiset.mem_sort _).mp hx)
      omega
    · rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
    · rw [Multiset.length_sort]
      calc Multiset.card p.parts ≤ p.parts.sum := by
            have := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1)
              (fun x hx => Nat.succ_le_of_lt (p.parts_pos hx))
            simpa using this
        _ = n := p.parts_sum
  · intro p _ q _ h
    apply Nat.Partition.ext
    have := congrArg (fun l : List ℕ => (l : Multiset ℕ)) h
    simpa only [Multiset.sort_eq] using this

/-- A permutation group `S_n` has at most as many conjugacy classes as `n` has partitions. -/
theorem card_conjClasses_perm_le (n : ℕ) :
    Nat.card (ConjClasses (Equiv.Perm (Fin n))) ≤ (partGen n n 1).length := by
  classical
  let f : ConjClasses (Equiv.Perm (Fin n)) → (Fintype.card (Fin n)).Partition :=
    Quotient.lift (fun σ => σ.partition) (fun _ _ h => Equiv.Perm.partition_eq_of_isConj.mp h)
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective a
    obtain ⟨τ, rfl⟩ := ConjClasses.mk_surjective b
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (Equiv.Perm.partition_eq_of_isConj.mpr hab)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := Nat.Partition _)] at h
  have h2 := card_partition_le (Fintype.card (Fin n))
  simpa only [Fintype.card_fin] using h.trans h2

/-- The parts at least two of a multiset of parts: the cycle type of a partition. -/
def bigParts (m : Multiset ℕ) : Multiset ℕ := m.filter (2 ≤ ·)

/-- The permutations whose cycle type has the parts `m` are even. -/
def isEvenParts (m : Multiset ℕ) : Bool :=
  decide (((bigParts m).sum + Multiset.card (bigParts m)) % 2 = 0)

/-- The cycle type has odd, pairwise distinct parts and at most one fixed point. -/
def splitsParts (n : ℕ) (m : Multiset ℕ) : Bool :=
  decide ((∀ c ∈ bigParts m, c % 2 = 1) ∧ n ≤ (bigParts m).sum + 1 ∧ (bigParts m).Nodup)

/-- The partitions of `n` with a property of their parts are at most as many as the generated
lists with that property. -/
theorem card_filter_partition_le (n : ℕ) (Q : Multiset ℕ → Bool) :
    (Finset.univ.filter fun p : Nat.Partition n => Q p.parts = true).card ≤
      ((partGen n n 1).filter fun l : List ℕ => Q (l : Multiset ℕ)).length := by
  classical
  refine le_trans ?_ (List.toFinset_card_le _)
  refine Finset.card_le_card_of_injOn (fun p => p.parts.sort) ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, Multiset.sort_eq, hp,
      and_true]
    refine mem_partGen _ n n 1 (Multiset.pairwise_sort _ _) (fun x hx => ?_) ?_ ?_
    · have := p.parts_pos ((Multiset.mem_sort _).mp hx)
      omega
    · rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
    · rw [Multiset.length_sort]
      calc Multiset.card p.parts ≤ p.parts.sum := by
            have := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1)
              (fun x hx => Nat.succ_le_of_lt (p.parts_pos hx))
            simpa using this
        _ = n := p.parts_sum
  · intro p _ q _ h
    apply Nat.Partition.ext
    have := congrArg (fun l : List ℕ => (l : Multiset ℕ))
      (show p.parts.sort = q.parts.sort from h)
    simpa only [Multiset.sort_eq] using this

/-- An even permutation has a partition with even parts. -/
theorem isEvenParts_partition {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : σ ∈ alternatingGroup (Fin n)) : isEvenParts σ.partition.parts = true := by
  have hs : Equiv.Perm.sign σ = 1 := hσ
  rw [Equiv.Perm.sign_of_cycleType] at hs
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have he := (neg_one_pow_eq_one_iff_even hne).mp hs
  rw [isEvenParts, decide_eq_true_eq, bigParts, Equiv.Perm.filter_parts_partition_eq_cycleType]
  exact Nat.even_iff.mp he

/-- If the parts of the partition of `σ` do not split, an odd permutation commutes with `σ`. -/
theorem exists_odd_commute {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h : splitsParts n σ.partition.parts = false) :
    ∃ ζ : Equiv.Perm (Fin n), ζ ∉ alternatingGroup (Fin n) ∧ ζ * σ = σ * ζ := by
  have hn : ¬ (Subgroup.centralizer {σ} ≤ alternatingGroup (Fin n)) := by
    rw [Equiv.Perm.centralizer_le_alternating_iff]
    rintro ⟨h1, h2, h3⟩
    rw [splitsParts, bigParts, Equiv.Perm.filter_parts_partition_eq_cycleType,
      decide_eq_false_iff_not] at h
    apply h
    refine ⟨fun c hc => Nat.odd_iff.mp (h1 c hc), by simpa using h2,
      Multiset.nodup_iff_count_le_one.mpr h3⟩
  rw [IsConcreteLE.not_le_iff_exists] at hn
  obtain ⟨ζ, hζ, hζA⟩ := hn
  refine ⟨ζ, hζA, ?_⟩
  rw [Subgroup.mem_centralizer_iff] at hζ
  exact (hζ σ (Set.mem_singleton σ)).symm

/-- A permutation outside the alternating group has sign `-1`. -/
theorem sign_eq_neg_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : σ ∉ alternatingGroup (Fin n)) :
    Equiv.Perm.sign σ = -1 :=
  (Int.units_eq_one_or _).resolve_left h

/-- The alternating group `A_n` has at most as many conjugacy classes as there are partitions
of `n` into an even cycle type, plus the number of those cycle types that split. -/
theorem card_conjClasses_alt_le (n : ℕ) :
    Nat.card (ConjClasses (alternatingGroup (Fin n))) ≤
      ((partGen n n 1).filter fun l : List ℕ => isEvenParts (l : Multiset ℕ)).length +
      ((partGen n n 1).filter fun l : List ℕ => splitsParts n (l : Multiset ℕ)).length := by
  classical
  let G := alternatingGroup (Fin n)
  let N := Fintype.card (Fin n)
  let f : ConjClasses G → N.Partition :=
    Quotient.lift (fun g : G => (g : Equiv.Perm (Fin n)).partition) (fun g h hgh => by
      obtain ⟨c, hc⟩ := isConj_iff.mp hgh
      apply Equiv.Perm.partition_eq_of_isConj.mp
      refine isConj_iff.mpr ⟨c, ?_⟩
      rw [← hc]
      rfl)
  have hf : ∀ g : G, f (ConjClasses.mk g) = (g : Equiv.Perm (Fin n)).partition := fun _ => rfl
  let B : N.Partition → ConjClasses G := fun p => Classical.epsilon (fun c => f c = p)
  have hB : ∀ c, f (B (f c)) = f c := fun c =>
    Classical.epsilon_spec (p := fun c' => f c' = f c) ⟨c, rfl⟩
  -- conjugating by an even permutation gives conjugacy in `A_n`
  have hconj : ∀ (g h : G) (σ : Equiv.Perm (Fin n)), σ ∈ G →
      σ * (g : Equiv.Perm (Fin n)) * σ⁻¹ = h → ConjClasses.mk g = ConjClasses.mk h := by
    intro g h σ hσ he
    refine ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨⟨σ, hσ⟩, Subtype.ext ?_⟩)
    simpa using he
  -- the conjugating permutation from the base class
  have hodd : ∀ c, c ≠ B (f c) → ∀ g gb : G, ConjClasses.mk g = c → ConjClasses.mk gb = B (f c) →
      ∀ σ : Equiv.Perm (Fin n), σ * (gb : Equiv.Perm (Fin n)) * σ⁻¹ = g → σ ∉ G := by
    intro c hc g gb hg hgb σ he hσ
    have h := hconj gb g σ hσ he
    rw [hgb, hg] at h
    exact hc h.symm
  have hexists : ∀ c, ∃ g gb : G, ConjClasses.mk g = c ∧ ConjClasses.mk gb = B (f c) ∧
      ∃ σ : Equiv.Perm (Fin n), σ * (gb : Equiv.Perm (Fin n)) * σ⁻¹ = g := by
    intro c
    obtain ⟨g, hg⟩ := ConjClasses.mk_surjective c
    obtain ⟨gb, hgb⟩ := ConjClasses.mk_surjective (B (f c))
    have hp : (gb : Equiv.Perm (Fin n)).partition = (g : Equiv.Perm (Fin n)).partition := by
      rw [← hf, ← hf, hgb, hg, hB]
    obtain ⟨σ, hσ⟩ := isConj_iff.mp (Equiv.Perm.partition_eq_of_isConj.mpr hp)
    exact ⟨g, gb, hg, hgb, σ, hσ⟩
  let Φ : ConjClasses G → N.Partition × Bool := fun c => (f c, decide (c = B (f c)))
  have hΦ : Function.Injective Φ := by
    intro c c' h
    simp only [Φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hc : c = B (f c)
    · have hd : decide (c' = B (f c')) = true := by rw [← h2]; exact decide_eq_true hc
      have hc' : c' = B (f c') := of_decide_eq_true hd
      rw [hc, hc', h1]
    · have hc' : c' ≠ B (f c) := by
        intro hc'
        rw [h1] at hc'
        have hd : decide (c = B (f c)) = true := by rw [h2]; exact decide_eq_true hc'
        exact hc (of_decide_eq_true hd)
      obtain ⟨g, gb, hg, hgb, σ, hσ⟩ := hexists c
      obtain ⟨g', gb', hg', hgb', σ', hσ'⟩ := hexists c'
      rw [← h1] at hgb'
      have hσo := hodd c hc g gb hg hgb σ hσ
      -- move the second conjugation to the base `gb`
      obtain ⟨τ, hτ⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hgb.trans hgb'.symm))
      have hσ'' : (σ' * (τ : Equiv.Perm (Fin n))) * (gb : Equiv.Perm (Fin n)) *
          (σ' * (τ : Equiv.Perm (Fin n)))⁻¹ = g' := by
        rw [← hσ', ← hτ]; simp [mul_assoc]
      have hc'' : c' ≠ B (f c') := by rw [← h1]; exact hc'
      have hσo' := hodd c' hc'' g' gb (by rw [hg']) (by rw [← h1]; exact hgb) _ hσ''
      have heven : (σ' * (τ : Equiv.Perm (Fin n))) * σ⁻¹ ∈ G := by
        show Equiv.Perm.sign _ = 1
        rw [map_mul, map_inv, sign_eq_neg_one hσo', sign_eq_neg_one hσo]
        decide
      rw [← hg, ← hg']
      refine hconj g g' _ heven ?_
      rw [← hσ'', ← hσ]
      group
  -- the image lies in two filtered sets
  have hN : N = n := Fintype.card_fin n
  have himage : Finset.univ.image Φ ⊆
      (Finset.univ.filter fun p : N.Partition => isEvenParts p.parts = true) ×ˢ {true} ∪
      (Finset.univ.filter fun p : N.Partition => splitsParts n p.parts = true) ×ˢ {false} := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨g, gb, hg, hgb, σ, hσ⟩ := hexists c
    have hev : isEvenParts (f c).parts = true := by
      rw [← hg, hf]; exact isEvenParts_partition _ g.2
    by_cases hc : c = B (f c)
    · refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩
      · exact Finset.mem_singleton.mpr (decide_eq_true hc)
    · refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨?_, ?_⟩)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hs
        rw [Bool.not_eq_true] at hs
        have hpb : (f c).parts = (gb : Equiv.Perm (Fin n)).partition.parts := by
          rw [← hf, hgb, hB]
        rw [hpb] at hs
        obtain ⟨ζ, hζ, hcomm⟩ := exists_odd_commute (gb : Equiv.Perm (Fin n)) hs
        have hσo := hodd c hc g gb hg hgb σ hσ
        have heven : σ * ζ ∈ G := by
          show Equiv.Perm.sign _ = 1
          rw [map_mul, sign_eq_neg_one hσo, sign_eq_neg_one hζ]
          decide
        apply hc
        have h := hconj gb g _ heven (by
          rw [← hσ, mul_inv_rev, mul_assoc σ ζ, hcomm]
          group)
        rw [hgb, hg] at h
        exact h.symm
      · exact Finset.mem_singleton.mpr (decide_eq_false hc)
  have h2 := Finset.card_le_card himage
  rw [Finset.card_image_of_injective _ hΦ, Finset.card_univ] at h2
  have h3 := h2.trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_product, Finset.card_singleton,
    Finset.card_singleton, mul_one, mul_one] at h3
  have hA := card_filter_partition_le N isEvenParts
  have hBc := card_filter_partition_le N (splitsParts n)
  rw [Nat.card_eq_fintype_card]
  have key := h3.trans (Nat.add_le_add hA hBc)
  rw [hN] at key
  exact key

theorem main (R : Type) [Field R] :
    3628776 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.alternatingGroupAlgebraMultiplication 10 R)) := by
  have h : 2 * Nat.card (alternatingGroup (Fin 10)) - Nat.card (ConjClasses (alternatingGroup (Fin 10))) ≤
      OpenTanuki.StraightLine.multiplicativeComplexity
        (OpenTanuki.bilinearPolynomials (Catalogue.alternatingGroupAlgebraMultiplication 10 R)) :=
    two_mul_card_sub_le_multiplicativeComplexity_monoidAlgebra R _
  have hc := card_conjClasses_alt_le 10
  have hl : ((partGen 10 10 1).filter fun l : List ℕ => isEvenParts (l : Multiset ℕ)).length = 22 ∧
      ((partGen 10 10 1).filter fun l : List ℕ => splitsParts 10 (l : Multiset ℕ)).length = 2 := by
    decide
  have hG : Nat.card (alternatingGroup (Fin 10)) = 1814400 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]; rfl
  omega

end AlternatingGroupAlgebras.R022153