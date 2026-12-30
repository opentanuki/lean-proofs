import Catalogue.AlternatingGroupAlgebras
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.RepresentationTheory.CharacterDegrees
import OpenTanuki.Standard.Strassen
import OpenTanuki.Catalogue.StructuredMatMul

set_option Elab.async false

namespace AlternatingGroupAlgebras.R022135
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

section Laderman

open SparseDecomposition

private noncomputable def ladermanPart0 : List (Term 9 9 9 ℤ) := [
  ⟨[(0, 1), (1, 1), (2, 1), (3, -1), (4, -1), (7, -1), (8, -1)], [(4, 1)], [(1, 1)]⟩,
  ⟨[(0, 1), (3, -1)], [(1, -1), (4, 1)], [(3, 1), (4, 1)]⟩,
  ⟨[(4, 1)], [(0, -1), (1, 1), (3, 1), (4, -1), (5, -1), (6, -1), (8, 1)], [(3, 1)]⟩,
  ⟨[(0, -1), (3, 1), (4, 1)], [(0, 1), (1, -1), (4, 1)], [(1, 1), (3, 1), (4, 1)]⟩,
  ⟨[(3, 1), (4, 1)], [(0, -1), (1, 1)], [(1, 1), (4, 1)]⟩,
  ⟨[(0, 1)], [(0, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (8, 1)]⟩,
  ⟨[(0, -1), (6, 1), (7, 1)], [(0, 1), (2, -1), (5, 1)], [(2, 1), (6, 1), (8, 1)]⟩,
  ⟨[(0, -1), (6, 1)], [(2, 1), (5, -1)], [(6, 1), (8, 1)]⟩,
  ⟨[(6, 1), (7, 1)], [(0, -1), (2, 1)], [(2, 1), (8, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (4, -1), (5, -1), (6, -1), (7, -1)], [(5, 1)], [(2, 1)]⟩,
  ⟨[(7, 1)], [(0, -1), (2, 1), (3, 1), (4, -1), (5, -1), (6, -1), (7, 1)], [(6, 1)]⟩,
  ⟨[(2, -1), (7, 1), (8, 1)], [(4, 1), (6, 1), (7, -1)], [(1, 1), (6, 1), (7, 1)]⟩,
  ⟨[(2, 1), (8, -1)], [(4, 1), (7, -1)], [(6, 1), (7, 1)]⟩,
  ⟨[(2, 1)], [(6, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(7, 1), (8, 1)], [(6, -1), (7, 1)], [(1, 1), (7, 1)]⟩,
  ⟨[(2, -1), (4, 1), (5, 1)], [(5, 1), (6, 1), (8, -1)], [(2, 1), (3, 1), (5, 1)]⟩,
  ⟨[(2, 1), (5, -1)], [(5, 1), (8, -1)], [(3, 1), (5, 1)]⟩,
  ⟨[(4, 1), (5, 1)], [(6, -1), (8, 1)], [(2, 1), (5, 1)]⟩,
  ⟨[(1, 1)], [(3, 1)], [(0, 1)]⟩,
  ⟨[(5, 1)], [(7, 1)], [(4, 1)]⟩,
  ⟨[(3, 1)], [(2, 1)], [(5, 1)]⟩,
  ⟨[(6, 1)], [(1, 1)], [(7, 1)]⟩,
  ⟨[(8, 1)], [(8, 1)], [(8, 1)]⟩
]

private noncomputable def ladermanTerms : List (Term 9 9 9 ℤ) := ladermanPart0
private noncomputable def ladermanTarget := Tensor.matMulSparse (R := ℤ) 3 3 3

private theorem ladermanSlice0 : checkSlice ladermanTerms 0 (ladermanTarget 0) = true := by
  decide +kernel
private theorem ladermanSlice1 : checkSlice ladermanTerms 1 (ladermanTarget 1) = true := by
  decide +kernel
private theorem ladermanSlice2 : checkSlice ladermanTerms 2 (ladermanTarget 2) = true := by
  decide +kernel
private theorem ladermanSlice3 : checkSlice ladermanTerms 3 (ladermanTarget 3) = true := by
  decide +kernel
private theorem ladermanSlice4 : checkSlice ladermanTerms 4 (ladermanTarget 4) = true := by
  decide +kernel
private theorem ladermanSlice5 : checkSlice ladermanTerms 5 (ladermanTarget 5) = true := by
  decide +kernel
private theorem ladermanSlice6 : checkSlice ladermanTerms 6 (ladermanTarget 6) = true := by
  decide +kernel
private theorem ladermanSlice7 : checkSlice ladermanTerms 7 (ladermanTarget 7) = true := by
  decide +kernel
private theorem ladermanSlice8 : checkSlice ladermanTerms 8 (ladermanTarget 8) = true := by
  decide +kernel

private theorem ladermanChecked (i : Fin 9) : checkSlice ladermanTerms i (ladermanTarget i) = true := by
  fin_cases i
  · exact ladermanSlice0
  · exact ladermanSlice1
  · exact ladermanSlice2
  · exact ladermanSlice3
  · exact ladermanSlice4
  · exact ladermanSlice5
  · exact ladermanSlice6
  · exact ladermanSlice7
  · exact ladermanSlice8

/-- Laderman's integer decomposition of `⟨3, 3, 3⟩` with `23` terms. -/
noncomputable def ladermanDecomposition : Decomposition (Tensor.matMul (R := ℤ) 3 3 3) 23 := by
  have count : ladermanTerms.length = 23 := by decide +kernel
  simpa only [ladermanTarget, Tensor.toTensor_matMulSparse, count] using
    ofCheckedSlices ladermanTerms ladermanTarget ladermanChecked

/-- Over every field, `3 × 3` matrix multiplication has rank at most `23`. -/
theorem tensorRank_matMul_three_le (F : Type*) [Field F] :
    tensorRank (Tensor.matMul (R := F) 3 3 3) ≤ 23 := by
  simpa only [Tensor.matMul_map] using tensorRank_le (ladermanDecomposition.map (Int.castRingHom F))

end Laderman

section

open SparseDecomposition

def mm4TermsPart0 : List (Term 16 16 16 ℤ) := [
  ⟨[(0, -1), (4, 1), (8, 1)], [(0, -1), (1, -1), (2, 1)], [(8, -4), (9, -4), (10, -4)]⟩,
  ⟨[(10, 1), (14, 1)], [(1, 1), (2, -1), (3, -1), (5, 1), (6, -1), (7, -1), (9, -1), (10, 1), (11, 1)], [(2, -4), (6, -4), (14, 4)]⟩,
  ⟨[(12, -1), (14, -1), (15, 1)], [(9, 1)], [(9, 4), (10, 4), (11, 4), (13, -4), (14, -4), (15, -4)]⟩,
  ⟨[(0, -1), (1, 2), (2, 1), (12, -2), (13, 2), (15, 2)], [(5, 1), (12, 1)], [(0, -2), (1, 2), (3, 2), (12, 2), (14, 1), (15, -1)]⟩,
  ⟨[(5, -1), (6, -1), (7, 1)], [(7, -1), (11, 1), (15, 1)], [(7, 4), (11, -4), (15, 4)]⟩,
  ⟨[(5, 1), (9, 1)], [(0, -1), (1, 1), (3, -1), (4, -1), (5, 1), (7, -1), (8, 1), (9, -1), (11, 1)], [(0, -4), (4, -4), (12, 4)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1), (12, -1), (13, 1), (14, 1)], [(8, 1)], [(8, -4), (10, -4), (11, 4), (12, 4), (14, 4), (15, -4)]⟩,
  ⟨[(4, -1), (6, -1), (7, 1)], [(3, 1), (11, 1), (15, 1)], [(1, -4), (2, -4), (3, -4), (5, -4), (6, -4), (7, -4)]⟩,
  ⟨[(2, -2), (6, 2), (9, -1), (11, 1)], [(6, -1), (8, 1), (9, 1), (14, 1)], [(4, 1), (5, 1), (10, 2), (14, -2)]⟩,
  ⟨[(11, 1), (15, 1)], [(1, -1), (2, 1), (3, 1), (5, -1), (6, 1), (7, 1), (13, -1), (14, 1), (15, 1)], [(5, 4), (9, -4)]⟩,
  ⟨[(4, -1), (5, 1), (6, 1)], [(3, -1), (7, -1), (11, 1)], [(0, -4), (2, -4), (3, 4), (4, -4), (6, -4), (7, 4), (12, 4), (14, 4), (15, -4)]⟩,
  ⟨[(0, -1), (2, -1), (7, 2), (11, 2)], [(0, 1), (1, -1), (3, 1), (8, 1), (9, -1), (11, 1), (12, 2), (14, -1), (15, 1)], [(1, 2), (4, 1), (5, 1)]⟩,
  ⟨[(15, 1)], [(5, -1), (9, 1), (13, 1)], [(5, 4), (9, -4), (13, 4)]⟩,
  ⟨[(12, -1), (13, 1), (15, 1)], [(5, 1)], [(0, 4), (1, -4), (3, -4), (12, -4), (13, 4), (15, 4)]⟩,
  ⟨[(9, -1), (10, -2), (11, 1), (12, -2), (14, -2), (15, 2)], [(1, 1), (2, -1), (3, -1), (9, 1)], [(9, -2), (10, -2), (11, -2), (14, 1), (15, 1)]⟩,
  ⟨[(7, 1), (11, 1)], [(0, 1), (1, -1), (3, 1), (8, 1), (9, -1), (11, 1), (12, 1), (13, -1), (15, 1)], [(1, -4), (5, -4)]⟩,
  ⟨[(0, 1), (1, -2), (2, -1), (9, -2), (10, -2), (11, 2), (13, -2), (14, -2), (15, 2)], [(5, -1), (6, 1), (7, 1), (12, 1), (14, -1), (15, 1)], [(3, -2), (14, -1), (15, 1)]⟩,
  ⟨[(1, -1), (5, 1), (9, 1)], [(4, -1), (5, -1), (6, 1)], [(0, 4), (12, -4)]⟩,
  ⟨[(0, -1), (2, 1), (5, 2), (9, 2)], [(0, -1), (1, 1), (3, -1), (5, 2), (6, -1), (7, -1), (8, 1), (9, -1), (11, 1)], [(0, 2), (4, 1), (5, 1), (12, -2)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (4, -1), (5, 1), (6, 1)], [(6, 1)], [(0, -4), (2, -4), (3, 4), (12, 4), (14, 4), (15, -4)]⟩,
  ⟨[(12, 1)], [(1, -1), (5, -1), (9, 1)], [(0, 4), (1, 4), (2, 4), (4, 4), (5, 4), (6, 4), (12, -4), (13, -4), (14, -4)]⟩,
  ⟨[(0, 1), (2, 1), (4, -2), (6, -2), (7, 2)], [(3, 1), (11, 1), (14, 1), (15, 1)], [(1, 2), (2, 2), (3, 2), (4, 1), (5, 1), (6, 2)]⟩,
  ⟨[(1, 1), (13, 1)], [(4, -1), (8, 1), (12, 1)], [(4, -4), (8, 4), (12, -4)]⟩,
  ⟨[(2, -1), (6, 1)], [(6, -1), (10, 1), (14, 1)], [(6, 4), (10, -4), (14, 4)]⟩,
  ⟨[(5, -2), (6, -2), (7, 2), (9, -1), (11, 1)], [(7, -1), (8, 1), (9, -1), (11, 2), (15, 1)], [(4, -1), (5, 1), (11, 2), (15, -2)]⟩,
  ⟨[(0, -1), (4, 1)], [(2, 1), (6, 1), (14, 1)], [(4, 4), (5, 4), (6, 4), (8, -4), (9, -4), (10, -4)]⟩,
  ⟨[(1, -1), (2, -1), (3, 1), (9, -1), (10, -1), (11, 1), (13, -1), (14, -1), (15, 1)], [(12, 1), (14, -1), (15, 1)], [(3, 4)]⟩,
  ⟨[(0, -2), (4, 2), (9, 1), (11, 1)], [(0, -1), (1, -1), (2, 2), (6, 1), (14, 1)], [(4, -1), (5, -1), (8, 2), (9, 2), (10, 2)]⟩,
  ⟨[(2, -1), (6, 1), (10, 1)], [(8, -1), (9, -1), (10, 1)], [(10, 4), (14, -4)]⟩,
  ⟨[(0, -1), (1, 1), (3, 1), (12, -1), (13, 1), (15, 1)], [(12, 1)], [(0, 4), (1, -4), (3, -4)]⟩,
  ⟨[(2, 1), (10, 1), (14, 1)], [(0, 1), (2, -1), (3, 1), (8, 1), (10, -1), (11, 1), (12, 1), (14, -1), (15, 1)], [(2, -4), (6, -4)]⟩,
  ⟨[(0, 1), (2, -1), (4, -2), (5, 2), (6, 2)], [(3, -1), (6, 1), (7, -1), (11, 1)], [(0, 2), (2, 2), (3, -2), (4, 1), (5, 1), (6, 2), (12, -2), (14, -2), (15, 2)]⟩,
  ⟨[(5, -1), (6, -1), (7, 1), (9, -1), (10, -1), (11, 1)], [(8, 1), (9, -1), (11, 1)], [(11, -4), (15, 4)]⟩,
  ⟨[(0, -1), (2, 1), (12, -2)], [(0, 1), (1, -1), (5, -1), (8, 1), (9, 1), (12, 1)], [(0, 2), (1, 2), (2, 2), (4, 2), (5, 2), (6, 2), (12, -2), (14, -1), (15, 1)]⟩,
  ⟨[(4, -2), (5, 2), (7, 2), (9, 1), (11, 1)], [(0, -1), (1, 1), (7, 1), (15, 1)], [(4, 1), (5, -1), (8, -2), (9, 2), (11, 2)]⟩,
  ⟨[(0, 1), (2, 1), (3, -1), (4, -1), (6, -1), (7, 1)], [(14, 1)], [(1, -4), (2, -4), (3, -4)]⟩,
  ⟨[(1, 1), (9, 1), (13, 1)], [(0, 1), (2, -1), (3, 1), (4, 1), (6, -1), (7, 1), (12, 1), (14, -1), (15, 1)], [(4, -4), (8, 4)]⟩,
  ⟨[(1, -2), (9, -1), (11, 1), (13, -2)], [(0, 1), (2, -1), (3, 1), (6, -1), (7, 1), (8, 1), (12, 2), (14, -1), (15, 1)], [(4, -2), (8, 2), (14, 1), (15, -1)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1), (8, -1), (9, 1), (10, 1), (12, -1), (13, 1), (14, 1)], [(0, 1), (2, -1), (3, 1)], [(8, 4), (10, 4), (11, -4)]⟩,
  ⟨[(0, -1), (2, 1), (10, 2), (14, 2)], [(0, 1), (1, 1), (2, -2), (5, 1), (6, -1), (7, -1), (8, 1), (9, -1), (11, 2), (12, 1), (14, -1), (15, 1)], [(2, 2), (6, 2), (14, -1), (15, 1)]⟩
]

def mm4TermsPart1 : List (Term 16 16 16 ℤ) := [
  ⟨[(3, -1), (7, 1), (11, 1)], [(12, -1), (13, -1), (14, 1)], [(1, 4)]⟩,
  ⟨[(0, 1), (12, 1)], [(0, 1), (8, 1), (12, 1)], [(0, 4), (1, 4), (2, 4), (4, 4), (5, 4), (6, 4)]⟩,
  ⟨[(8, -1), (10, -1), (11, 1), (12, -1), (14, -1), (15, 1)], [(1, -1), (2, 1), (3, 1)], [(9, -4), (10, -4), (11, -4)]⟩,
  ⟨[(9, -1), (11, 1), (15, 2)], [(1, -1), (2, 1), (3, 1), (5, -2), (6, 1), (7, 1), (9, 1), (14, 1), (15, 1)], [(5, -2), (9, 2), (14, 1), (15, 1)]⟩,
  ⟨[(4, -1), (5, 1), (7, 1), (8, -1), (9, 1), (11, 1)], [(0, 1), (1, -1), (3, 1)], [(8, -4), (9, 4), (11, 4)]⟩,
  ⟨[(4, -1), (5, 1), (7, 1)], [(3, 1), (7, 1), (15, 1)], [(4, -4), (5, 4), (7, 4), (8, 4), (9, -4), (11, -4)]⟩,
  ⟨[(9, -1), (10, -1), (11, 1), (13, -1), (14, -1), (15, 1)], [(5, -1), (6, 1), (7, 1)], [(3, 4), (15, -4)]⟩,
  ⟨[(0, 2), (1, -2), (2, -2), (9, -1), (10, -2), (11, 1), (12, 2), (13, -2), (14, -2)], [(0, -1), (2, 1), (3, -1), (8, 1)], [(8, -2), (10, -2), (11, 2), (14, 1), (15, -1)]⟩
]

def mm4Terms : List (Term 16 16 16 ℤ) :=
  mm4TermsPart0 ++ mm4TermsPart1

/-- `4` times the integer tensor `⟨4, 4, 4⟩`, listed slice by slice. -/
def mm4Target : Fin 16 → Slice 16 16 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 4 * (Tensor.matMul 4 4 4 : Tensor _ _ _ ℤ) i j o

theorem mm4Slice0 : checkSlice mm4Terms 0 (mm4Target 0) = true := by
  decide +kernel

theorem mm4Slice1 : checkSlice mm4Terms 1 (mm4Target 1) = true := by
  decide +kernel

theorem mm4Slice2 : checkSlice mm4Terms 2 (mm4Target 2) = true := by
  decide +kernel

theorem mm4Slice3 : checkSlice mm4Terms 3 (mm4Target 3) = true := by
  decide +kernel

theorem mm4Slice4 : checkSlice mm4Terms 4 (mm4Target 4) = true := by
  decide +kernel

theorem mm4Slice5 : checkSlice mm4Terms 5 (mm4Target 5) = true := by
  decide +kernel

theorem mm4Slice6 : checkSlice mm4Terms 6 (mm4Target 6) = true := by
  decide +kernel

theorem mm4Slice7 : checkSlice mm4Terms 7 (mm4Target 7) = true := by
  decide +kernel

theorem mm4Slice8 : checkSlice mm4Terms 8 (mm4Target 8) = true := by
  decide +kernel

theorem mm4Slice9 : checkSlice mm4Terms 9 (mm4Target 9) = true := by
  decide +kernel

theorem mm4Slice10 : checkSlice mm4Terms 10 (mm4Target 10) = true := by
  decide +kernel

theorem mm4Slice11 : checkSlice mm4Terms 11 (mm4Target 11) = true := by
  decide +kernel

theorem mm4Slice12 : checkSlice mm4Terms 12 (mm4Target 12) = true := by
  decide +kernel

theorem mm4Slice13 : checkSlice mm4Terms 13 (mm4Target 13) = true := by
  decide +kernel

theorem mm4Slice14 : checkSlice mm4Terms 14 (mm4Target 14) = true := by
  decide +kernel

theorem mm4Slice15 : checkSlice mm4Terms 15 (mm4Target 15) = true := by
  decide +kernel

theorem mm4Checked : check mm4Terms mm4Target = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact mm4Slice0
  · exact mm4Slice1
  · exact mm4Slice2
  · exact mm4Slice3
  · exact mm4Slice4
  · exact mm4Slice5
  · exact mm4Slice6
  · exact mm4Slice7
  · exact mm4Slice8
  · exact mm4Slice9
  · exact mm4Slice10
  · exact mm4Slice11
  · exact mm4Slice12
  · exact mm4Slice13
  · exact mm4Slice14
  · exact mm4Slice15

theorem mm4Length_terms : mm4Terms.length = 48 := by
  decide +kernel

theorem mm4MatMul_cast (S : Type) [CommRing S] :
    (fun i j o => ((Tensor.matMul 4 4 4 : Tensor _ _ _ ℤ) i j o : S)) = Tensor.matMul 4 4 4 := by
  funext i j o
  simp only [Tensor.matMul]
  split_ifs <;> simp

/-- Over every commutative ring in which `4` is a unit, `⟨4, 4, 4⟩` has tensor rank at
most `48`. -/
theorem mm4Rank_le (S : Type) [CommRing S] (hD : IsUnit ((4 : ℤ) : S)) :
    tensorRank (Tensor.matMul 4 4 4 : Tensor _ _ _ S) ≤ 48 := by
  have h := StructuredMatMul.tensorRank_le_of_check (Tensor.matMul 4 4 4) 4 mm4Terms mm4Checked S hD
  rwa [mm4MatMul_cast, mm4Length_terms] at h

end

section

open SparseDecomposition

def mm5TermsPart0 : List (Term 25 25 25 ℤ) := [
  ⟨[(14, -1)], [(7, -1), (8, -1), (9, -1), (12, 1), (13, 1), (14, 1), (22, 1), (23, 1), (24, 1)], [(4, -1), (14, -1)]⟩,
  ⟨[(8, 1), (21, -1)], [(0, 1), (5, 1), (15, -1), (17, -1)], [(7, -1), (20, -1), (22, 1)]⟩,
  ⟨[(3, 1), (8, -1), (16, 1), (17, 1), (18, 1)], [(1, 1), (16, -1)], [(11, -1), (16, -1), (21, -1)]⟩,
  ⟨[(0, -1), (3, -1), (10, 1), (13, 1), (20, -1), (23, -1)], [(1, 1), (4, -1), (11, 1), (14, -1)], [(24, 1)]⟩,
  ⟨[(2, 1), (4, -1), (7, -1), (9, 1)], [(13, 1)], [(6, 1), (8, -1), (9, 1), (16, -1), (18, 1), (19, -1)]⟩,
  ⟨[(6, 1), (9, 1), (21, 1)], [(6, 1), (9, -1), (11, -1), (14, 1), (22, 1), (23, 1), (24, 1)], [(7, 1), (24, -1)]⟩,
  ⟨[(24, -1)], [(21, 1), (22, 1), (23, 1)], [(2, 1), (22, -1), (24, 1)]⟩,
  ⟨[(9, 1), (19, 1)], [(20, -1), (21, 1), (23, 1)], [(0, -1), (15, -1), (17, 1), (19, -1), (20, 1)]⟩,
  ⟨[(8, 1), (16, -1), (18, -1), (19, -1), (23, 1)], [(1, -1), (4, 1), (11, -1), (14, 1), (16, 1), (19, -1), (22, 1), (23, 1), (24, 1)], [(17, -1), (24, -1)]⟩,
  ⟨[(2, 1), (4, -1), (9, 1), (19, 1)], [(10, 1), (13, -1), (21, 1)], [(0, 1), (15, 1), (16, 1), (17, -1), (19, 1), (20, -1)]⟩,
  ⟨[(2, -1)], [(11, -1), (21, -1)], [(1, 1), (11, 1)]⟩,
  ⟨[(0, 1), (3, 1), (6, -1), (7, -1), (8, -1), (10, -1), (13, -1), (16, 1), (17, 1), (18, 1), (20, 1), (21, -1), (22, -1)], [(1, 1), (11, 1), (14, -1)], [(11, -1), (24, 1)]⟩,
  ⟨[(8, -1)], [(0, 1), (5, 1), (15, -1)], [(0, 1), (1, 1), (2, -1), (4, 1), (5, 1), (6, 1), (7, -1), (9, 1), (20, -1), (21, -1), (22, 1), (24, -1)]⟩,
  ⟨[(2, 1), (4, -1), (10, 1), (11, -1), (12, -1), (22, 1), (24, -1)], [(2, 1), (13, -1)], [(12, 1), (22, 1), (23, -1)]⟩,
  ⟨[(5, 1), (6, -1)], [(8, 1)], [(5, -1), (7, 1), (8, -1), (15, 1), (17, -1), (18, 1)]⟩,
  ⟨[(2, -1), (4, 1), (9, -1)], [(13, -1), (21, 1)], [(0, 1), (2, -1), (3, 1), (6, -1), (8, 1), (9, -1), (15, 1), (16, 1), (17, -1), (19, 1), (20, -1), (22, 1), (23, -1)]⟩,
  ⟨[(9, 1)], [(6, -1), (9, 1), (11, 1), (14, -1), (21, 1), (24, -1)], [(5, -1), (7, 1), (9, -1), (15, 1), (17, -1), (19, 1)]⟩,
  ⟨[(15, -1), (18, -1)], [(18, -1)], [(1, 1), (3, -1), (4, 1), (16, -1), (18, 1), (19, -1), (21, -1), (23, 1), (24, -1)]⟩,
  ⟨[(0, 1), (1, -1), (14, -1)], [(3, -1), (4, -1), (13, -1), (23, -1)], [(4, -1), (13, 1), (14, -1)]⟩,
  ⟨[(8, -1)], [(18, -1)], [(1, -1), (3, 1), (4, -1), (6, -1), (8, 1), (9, -1), (21, 1), (23, -1), (24, 1)]⟩,
  ⟨[(1, -1)], [(0, 1), (1, -1), (3, -1), (5, 1), (6, -1), (8, -1), (15, -1), (16, 1), (18, 1)], [(1, 1), (6, 1), (21, -1)]⟩,
  ⟨[(0, -1), (1, 1), (4, 1), (9, -1), (19, -1)], [(0, -1), (13, -1), (23, -1)], [(0, 1), (15, 1), (17, -1), (18, 1), (20, -1)]⟩,
  ⟨[(6, 1), (21, 1)], [(7, -1), (8, -1), (9, -1), (12, 1), (13, 1), (14, 1), (22, 1), (23, 1), (24, 1)], [(7, -1)]⟩,
  ⟨[(5, -1), (6, 1), (7, 1), (15, 1), (16, -1), (17, -1), (20, -1), (21, 1), (22, 1)], [(1, 1)], [(11, -1), (21, -1)]⟩,
  ⟨[(1, -1), (6, 1), (7, 1), (11, 1)], [(6, -1), (11, 1), (14, -1)], [(9, -1), (11, -1), (24, 1)]⟩,
  ⟨[(1, -1), (2, -1), (3, -1), (11, 1), (12, 1), (13, 1), (21, -1), (22, -1), (23, -1)], [(15, -1), (17, -1)], [(20, 1)]⟩,
  ⟨[(1, -1), (3, -1), (14, -1)], [(0, 1), (10, 1), (15, -1), (18, 1), (19, 1), (20, 1)], [(4, -1), (10, -1), (12, 1), (14, -1)]⟩,
  ⟨[(3, 1), (8, -1)], [(16, 1), (18, 1)], [(0, 1), (1, 1), (2, -1), (4, 1), (10, 1), (12, -1), (14, 1), (16, -1), (21, -1)]⟩,
  ⟨[(1, 1), (6, -1), (9, -1), (11, -1)], [(6, -1), (9, 1), (11, 1), (14, -1)], [(9, -1), (24, 1)]⟩,
  ⟨[(0, -1), (1, 1), (4, 1), (24, 1)], [(2, 1), (13, -1), (23, -1)], [(2, -1), (22, 1), (23, -1)]⟩,
  ⟨[(0, -1), (1, 1), (4, 1), (9, -1)], [(13, -1), (23, -1)], [(0, -1), (2, 1), (3, -1), (15, -1), (17, 1), (18, -1), (20, 1), (22, -1), (23, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (10, -1), (11, 1), (12, 1), (20, 1), (21, -1), (22, -1)], [(2, -1)], [(22, -1), (23, 1)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1), (10, 1), (11, -1), (12, -1), (20, -1), (21, 1), (22, 1)], [(11, 1), (14, -1)], [(11, -1)]⟩,
  ⟨[(2, -1), (4, 1), (24, 1)], [(12, 1), (13, 1), (21, -1)], [(2, -1), (21, -1), (22, 1), (24, -1)]⟩,
  ⟨[(6, -1), (8, -1), (9, -1), (16, 1), (18, 1), (19, 1), (21, -1), (23, -1), (24, -1)], [(22, -1), (23, -1), (24, -1)], [(24, 1)]⟩,
  ⟨[(2, -1), (4, 1), (12, 1), (14, -1), (22, -1), (24, 1)], [(0, -1), (2, -1), (10, -1), (12, -1), (15, 1), (17, 1)], [(12, -1)]⟩,
  ⟨[(11, 1), (13, 1), (14, 1)], [(0, -1), (10, -1), (15, 1), (18, -1), (19, -1)], [(10, 1), (12, -1)]⟩,
  ⟨[(2, -1), (4, 1), (7, 1), (9, -1), (10, -1), (11, 1), (12, 1), (17, 1), (19, -1)], [(0, 1), (13, 1)], [(10, -1), (15, 1), (17, -1), (18, 1), (20, -1)]⟩,
  ⟨[(6, 1), (8, 1), (16, 1)], [(0, -1), (5, -1)], [(5, -1)]⟩,
  ⟨[(10, -1), (11, 1), (14, 1)], [(3, 1), (4, 1), (13, 1)], [(13, -1)]⟩
]

def mm5TermsPart1 : List (Term 25 25 25 ℤ) := [
  ⟨[(2, -1), (4, 1), (7, 1), (9, -1), (17, 1), (19, -1)], [(10, 1), (13, -1)], [(10, -1), (15, 1), (16, 1), (17, -1), (19, 1), (20, -1)]⟩,
  ⟨[(8, 1), (23, 1)], [(17, 1)], [(17, 1), (20, -1), (22, 1)]⟩,
  ⟨[(11, -1), (14, -1)], [(2, -1), (3, -1), (4, -1), (7, -1), (8, -1), (9, -1), (17, 1), (18, 1), (19, 1)], [(12, 1)]⟩,
  ⟨[(18, 1)], [(15, 1)], [(15, 1)]⟩,
  ⟨[(16, 1), (17, 1)], [(1, 1), (10, -1), (11, 1), (13, 1), (16, -1)], [(16, 1), (17, -1), (19, 1)]⟩,
  ⟨[(3, -1), (8, 1), (13, 1), (16, -1), (17, -1), (18, -1)], [(1, -1), (11, -1), (14, 1), (16, 1)], [(11, 1), (19, -1), (24, -1)]⟩,
  ⟨[(1, 1), (11, -1)], [(0, 1), (3, -1), (4, -1), (5, 1), (8, -1), (9, -1), (15, -1), (18, 1), (19, 1)], [(9, -1), (12, -1), (14, 1), (24, 1)]⟩,
  ⟨[(3, 1), (8, -1), (15, 1), (18, 1)], [(1, 1), (18, 1)], [(1, -1), (3, 1), (4, -1), (13, 1), (14, -1), (16, 1), (21, 1)]⟩,
  ⟨[(6, -1), (7, -1), (21, -1)], [(6, 1), (11, -1), (12, -1), (13, -1)], [(7, 1), (21, -1), (24, -1)]⟩,
  ⟨[(1, -1), (4, -1), (24, -1)], [(0, 1), (2, 1), (10, 1), (12, 1), (15, -1), (17, -1), (20, 1), (22, 1)], [(2, -1)]⟩,
  ⟨[(1, 1), (3, 1), (4, 1), (9, -1), (19, -1)], [(0, -1), (10, -1), (20, -1)], [(0, -1), (20, 1)]⟩,
  ⟨[(7, 1), (16, -1)], [(6, -1), (10, -1), (11, 1), (13, 1)], [(5, -1), (15, 1), (16, 1), (17, -1), (19, 1)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1), (10, 1), (11, -1), (12, -1), (20, -1), (21, 1), (22, 1)], [(0, -1)], [(20, 1)]⟩,
  ⟨[(15, -1)], [(0, -1), (3, 1), (18, -1)], [(17, 1), (18, -1)]⟩,
  ⟨[(6, 1), (7, 1), (8, 1), (16, -1), (17, -1), (18, -1), (21, 1), (22, 1), (23, 1)], [(1, -1), (11, -1), (12, -1), (13, -1)], [(21, -1), (24, -1)]⟩,
  ⟨[(9, -1)], [(21, 1), (23, 1)], [(0, -1), (2, 1), (3, -1), (5, -1), (7, 1), (8, -1), (20, 1), (22, -1), (23, 1)]⟩,
  ⟨[(2, -1), (4, 1), (7, 1), (9, -1), (11, 1), (12, 1), (13, 1), (17, 1), (19, -1)], [(0, 1), (10, 1)], [(10, 1), (20, 1)]⟩,
  ⟨[(1, 1), (3, 1), (4, 1), (24, 1)], [(0, -1), (10, -1), (15, 1), (17, 1), (20, -1)], [(2, 1), (20, -1)]⟩,
  ⟨[(16, 1), (19, 1)], [(1, 1), (4, -1), (11, 1), (14, -1), (16, -1), (19, 1), (20, 1), (23, -1), (24, -1)], [(17, 1), (19, -1)]⟩,
  ⟨[(16, -1)], [(5, 1), (8, -1), (9, -1), (10, -1), (13, 1), (14, 1), (20, -1), (23, 1), (24, 1)], [(5, 1), (15, -1), (17, 1)]⟩,
  ⟨[(5, 1), (6, -1), (16, -1)], [(0, 1), (8, 1)], [(5, 1), (15, -1), (17, 1), (18, -1)]⟩,
  ⟨[(16, 1)], [(5, 1), (7, 1), (10, -1), (12, -1), (20, -1), (22, -1)], [(17, 1)]⟩,
  ⟨[(8, 1), (18, -1), (23, 1)], [(2, 1), (3, 1), (4, 1), (12, 1), (13, 1), (14, 1), (17, -1), (18, -1), (19, -1), (22, 1), (23, 1), (24, 1)], [(17, 1)]⟩,
  ⟨[(2, -1), (4, 1), (11, 1), (12, 1), (13, 1), (22, -1), (24, 1)], [(0, -1), (10, -1), (15, 1), (17, 1)], [(12, 1), (20, 1)]⟩,
  ⟨[(0, 1), (1, -1)], [(1, 1), (3, 1), (13, 1), (23, 1)], [(3, 1), (4, -1), (13, 1), (14, -1)]⟩,
  ⟨[(1, 1), (5, -1), (11, -1)], [(3, 1), (4, 1), (8, 1)], [(9, -1), (13, -1), (14, 1), (24, 1)]⟩,
  ⟨[(3, -1), (8, 1), (13, 1)], [(18, -1), (19, -1)], [(10, -1), (12, 1), (14, -1), (19, -1), (24, -1)]⟩,
  ⟨[(5, -1), (8, -1), (15, 1), (18, 1), (20, -1), (23, -1)], [(2, -1), (3, -1)], [(23, 1)]⟩,
  ⟨[(12, 1), (14, -1)], [(14, -1)], [(11, -1), (14, -1)]⟩,
  ⟨[(1, 1), (5, -1)], [(1, -1), (3, -1), (8, -1)], [(1, 1), (3, -1), (4, 1), (6, 1), (13, -1), (14, 1), (21, -1)]⟩,
  ⟨[(4, 1), (14, -1)], [(21, -1), (24, 1)], [(4, 1)]⟩,
  ⟨[(8, -1), (16, 1), (17, 1), (18, 1), (23, -1)], [(1, -1), (11, -1), (12, -1), (13, -1), (16, 1)], [(17, -1), (21, -1), (24, -1)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1), (5, 1), (6, -1), (7, -1), (10, 1), (11, -1), (12, -1), (15, 1), (16, -1), (17, -1)], [(0, -1)], [(15, -1), (17, 1), (18, -1)]⟩,
  ⟨[(21, 1)], [(0, -1), (2, -1), (5, -1), (7, -1), (15, 1), (17, 1)], [(7, 1), (22, -1)]⟩,
  ⟨[(1, 1)], [(5, -1), (7, -1), (10, 1), (12, 1), (20, 1), (22, 1)], [(2, -1), (4, 1), (12, -1), (14, 1)]⟩,
  ⟨[(5, 1), (21, 1)], [(2, 1), (8, -1)], [(7, 1), (23, -1)]⟩,
  ⟨[(10, -1), (11, 1), (12, 1)], [(13, 1)], [(10, 1), (12, -1), (13, 1), (15, -1), (17, 1), (18, -1), (20, 1), (22, -1), (23, 1)]⟩,
  ⟨[(1, 1), (6, -1), (7, -1)], [(6, -1)], [(6, 1), (11, -1), (21, -1)]⟩,
  ⟨[(1, -1), (8, -1), (11, 1)], [(0, 1), (5, 1), (15, -1), (18, 1), (19, 1)], [(9, -1), (10, 1), (12, -1), (14, 1), (24, 1)]⟩,
  ⟨[(0, -1), (3, -1), (5, 1), (8, 1), (10, 1), (13, 1), (15, -1), (18, -1)], [(4, -1)], [(13, 1), (14, -1), (24, -1)]⟩
]

def mm5TermsPart2 : List (Term 25 25 25 ℤ) := [
  ⟨[(1, -1), (14, -1)], [(0, -1), (3, 1), (4, 1), (7, 1), (8, 1), (9, 1), (10, -1), (12, -1), (15, 1), (18, -1), (19, -1), (20, -1), (22, -1)], [(4, -1), (12, 1), (14, -1)]⟩,
  ⟨[(5, -1)], [(3, -1), (8, -1)], [(1, -1), (3, 1), (4, -1), (6, -1), (8, 1), (9, -1), (21, 1), (23, -1), (24, 1)]⟩,
  ⟨[(2, 1), (14, -1)], [(14, -1), (21, -1)], [(4, -1), (11, 1)]⟩,
  ⟨[(3, 1), (8, -1), (13, -1), (15, 1), (18, 1)], [(4, 1), (18, 1)], [(13, -1), (14, 1), (19, 1), (24, 1)]⟩,
  ⟨[(3, 1), (8, -1), (13, -1), (16, 1), (18, 1), (19, 1)], [(1, 1), (4, -1), (11, 1), (14, -1), (16, -1), (19, 1)], [(19, 1), (24, 1)]⟩,
  ⟨[(8, -1), (15, 1), (18, 1), (23, -1)], [(2, 1), (3, 1), (18, -1)], [(17, 1), (23, 1)]⟩,
  ⟨[(9, -1), (16, 1)], [(6, 1), (9, -1), (11, -1), (14, 1), (20, -1), (23, 1), (24, 1)], [(5, 1), (15, -1), (17, 1), (19, -1)]⟩,
  ⟨[(2, -1), (4, 1)], [(21, -1)], [(1, -1), (3, 1), (4, -1), (6, -1), (8, 1), (9, -1), (21, 1), (23, -1), (24, 1)]⟩,
  ⟨[(1, -1), (8, -1)], [(0, 1), (5, 1), (15, -1), (16, 1), (18, 1)], [(0, -1), (1, -1), (2, 1), (4, -1), (6, -1), (10, -1), (12, 1), (14, -1), (21, 1)]⟩,
  ⟨[(7, -1)], [(6, 1), (11, -1), (13, -1)], [(5, 1), (6, 1), (7, -1), (9, 1), (15, -1), (16, -1), (17, 1), (19, -1)]⟩,
  ⟨[(1, -1), (3, -1)], [(0, -1), (10, -1), (15, 1), (16, -1), (18, -1), (20, -1)], [(0, -1), (2, 1), (4, -1), (10, -1), (12, 1), (14, -1)]⟩,
  ⟨[(2, 1), (4, -1), (22, 1), (24, -1)], [(12, -1), (13, -1)], [(12, -1), (21, 1), (22, -1), (24, 1)]⟩,
  ⟨[(0, -1), (3, -1), (5, 1), (8, 1), (15, -1), (18, -1)], [(1, -1)], [(1, 1), (3, -1), (4, 1), (11, 1), (13, -1), (14, 1)]⟩
]

def mm5Terms : List (Term 25 25 25 ℤ) :=
  mm5TermsPart0 ++ mm5TermsPart1 ++ mm5TermsPart2

/-- `1` times the integer tensor `⟨5, 5, 5⟩`, listed slice by slice. -/
def mm5Target : Fin 25 → Slice 25 25 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * (Tensor.matMul 5 5 5 : Tensor _ _ _ ℤ) i j o

theorem mm5Slice0 : checkSlice mm5Terms 0 (mm5Target 0) = true := by
  decide +kernel

theorem mm5Slice1 : checkSlice mm5Terms 1 (mm5Target 1) = true := by
  decide +kernel

theorem mm5Slice2 : checkSlice mm5Terms 2 (mm5Target 2) = true := by
  decide +kernel

theorem mm5Slice3 : checkSlice mm5Terms 3 (mm5Target 3) = true := by
  decide +kernel

theorem mm5Slice4 : checkSlice mm5Terms 4 (mm5Target 4) = true := by
  decide +kernel

theorem mm5Slice5 : checkSlice mm5Terms 5 (mm5Target 5) = true := by
  decide +kernel

theorem mm5Slice6 : checkSlice mm5Terms 6 (mm5Target 6) = true := by
  decide +kernel

theorem mm5Slice7 : checkSlice mm5Terms 7 (mm5Target 7) = true := by
  decide +kernel

theorem mm5Slice8 : checkSlice mm5Terms 8 (mm5Target 8) = true := by
  decide +kernel

theorem mm5Slice9 : checkSlice mm5Terms 9 (mm5Target 9) = true := by
  decide +kernel

theorem mm5Slice10 : checkSlice mm5Terms 10 (mm5Target 10) = true := by
  decide +kernel

theorem mm5Slice11 : checkSlice mm5Terms 11 (mm5Target 11) = true := by
  decide +kernel

theorem mm5Slice12 : checkSlice mm5Terms 12 (mm5Target 12) = true := by
  decide +kernel

theorem mm5Slice13 : checkSlice mm5Terms 13 (mm5Target 13) = true := by
  decide +kernel

theorem mm5Slice14 : checkSlice mm5Terms 14 (mm5Target 14) = true := by
  decide +kernel

theorem mm5Slice15 : checkSlice mm5Terms 15 (mm5Target 15) = true := by
  decide +kernel

theorem mm5Slice16 : checkSlice mm5Terms 16 (mm5Target 16) = true := by
  decide +kernel

theorem mm5Slice17 : checkSlice mm5Terms 17 (mm5Target 17) = true := by
  decide +kernel

theorem mm5Slice18 : checkSlice mm5Terms 18 (mm5Target 18) = true := by
  decide +kernel

theorem mm5Slice19 : checkSlice mm5Terms 19 (mm5Target 19) = true := by
  decide +kernel

theorem mm5Slice20 : checkSlice mm5Terms 20 (mm5Target 20) = true := by
  decide +kernel

theorem mm5Slice21 : checkSlice mm5Terms 21 (mm5Target 21) = true := by
  decide +kernel

theorem mm5Slice22 : checkSlice mm5Terms 22 (mm5Target 22) = true := by
  decide +kernel

theorem mm5Slice23 : checkSlice mm5Terms 23 (mm5Target 23) = true := by
  decide +kernel

theorem mm5Slice24 : checkSlice mm5Terms 24 (mm5Target 24) = true := by
  decide +kernel

theorem mm5Checked : check mm5Terms mm5Target = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact mm5Slice0
  · exact mm5Slice1
  · exact mm5Slice2
  · exact mm5Slice3
  · exact mm5Slice4
  · exact mm5Slice5
  · exact mm5Slice6
  · exact mm5Slice7
  · exact mm5Slice8
  · exact mm5Slice9
  · exact mm5Slice10
  · exact mm5Slice11
  · exact mm5Slice12
  · exact mm5Slice13
  · exact mm5Slice14
  · exact mm5Slice15
  · exact mm5Slice16
  · exact mm5Slice17
  · exact mm5Slice18
  · exact mm5Slice19
  · exact mm5Slice20
  · exact mm5Slice21
  · exact mm5Slice22
  · exact mm5Slice23
  · exact mm5Slice24

theorem mm5Length_terms : mm5Terms.length = 93 := by
  decide +kernel

theorem mm5MatMul_cast (S : Type) [CommRing S] :
    (fun i j o => ((Tensor.matMul 5 5 5 : Tensor _ _ _ ℤ) i j o : S)) = Tensor.matMul 5 5 5 := by
  funext i j o
  simp only [Tensor.matMul]
  split_ifs <;> simp

/-- Over every commutative ring, `⟨5, 5, 5⟩` has tensor rank at most `93`. -/
theorem mm5Rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 5 5 5 : Tensor _ _ _ S) ≤ 93 := by
  have h := StructuredMatMul.tensorRank_le_of_check (Tensor.matMul 5 5 5) 1 mm5Terms mm5Checked S
    (by simp)
  rwa [mm5MatMul_cast, mm5Length_terms] at h

end

/-- Upper bounds for the rank of `d × d` matrix multiplication over `ℂ`: `1`, `7`, `23`, `48`, `93`,
and `d⁴`. -/
def mmBound (d : ℕ) : ℕ :=
  if d = 1 then 1 else if d = 2 then 7 else if d = 3 then 23 else if d = 4 then 48 else
    if d = 5 then 93 else d ^ 4

theorem tensorRank_matMul_le_mmBound (d : ℕ) :
    tensorRank (Tensor.matMul d d d : Tensor _ _ _ ℂ) ≤ mmBound d := by
  unfold mmBound
  split_ifs with h1 h2 h3 h4 h5
  · subst h1; exact tensorRank_le_mul_left _
  · subst h2; exact tensorRank_matMul_two_le
  · subst h3; exact tensorRank_matMul_three_le ℂ
  · subst h4; exact mm4Rank_le ℂ (isUnit_iff_ne_zero.mpr (by norm_num))
  · subst h5; exact mm5Rank_le ℂ
  · have := tensorRank_le_mul_left (Tensor.matMul d d d : Tensor _ _ _ ℂ)
    calc _ ≤ d * d * (d * d) := this
      _ = d ^ 4 := by ring

/-- Over `ℂ`, the rank of a group algebra is at most the sum of the bounds `mmBound d` over its
Wedderburn blocks, counted by their sizes `c_v`, with `∑ c_v = k(G)` and `∑ v² c_v = |G|`. -/
theorem algebraRank_complex_le (G : Type) [Group G] [Fintype G] (D : ℕ)
    (hD : Nat.card G < (D + 1) ^ 2) :
    ∃ c : ℕ → ℕ, ∑ v ∈ Finset.range (D + 1), c v = Nat.card (ConjClasses G) ∧
      ∑ v ∈ Finset.range (D + 1), v ^ 2 * c v = Nat.card G ∧ c 0 = 0 ∧
      algebraRank ℂ (MonoidAlgebra ℂ G) ≤ ∑ v ∈ Finset.range (D + 1), mmBound v * c v := by
  classical
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨t, d, e, -, hd, hsum, -, -, hup⟩ := exists_monoidAlgebra_fourier ℂ G
  have ht : t = Nat.card (ConjClasses G) :=
    RepresentationTheory.card_blocks_eq_card_conjClasses e (fun i => Nat.pos_of_ne_zero (hd i).out)
  have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  have hdD : ∀ i, d i ∈ Finset.range (D + 1) := by
    intro i
    rw [Finset.mem_range]
    have hle : d i ^ 2 ≤ ∑ j, d j ^ 2 :=
      Finset.single_le_sum (f := fun j => d j ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    by_contra hlt
    have h1 : (D + 1) ^ 2 ≤ d i ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  let c : ℕ → ℕ := fun v => (Finset.univ.filter fun i => d i = v).card
  have hfib : ∀ g : ℕ → ℕ, ∑ v ∈ Finset.range (D + 1), g v * c v = ∑ i, g (d i) := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => hdD i)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
      smul_eq_mul, mul_comm]
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · have := hfib (fun _ => 1)
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at this
    rw [this, ht]
  · rw [hfib (fun v => v ^ 2), hG, hsum]
  · simp only [c, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
    exact fun i => (hd i).out
  · rw [hfib mmBound]
    exact hup.trans (Finset.sum_le_sum fun i _ => tensorRank_matMul_le_mmBound (d i))

/-- Permutations with pairwise different numbers of moved points are pairwise non-conjugate,
so they bound the number of conjugacy classes from below. -/
theorem le_card_conjClasses_of_support {n m : ℕ} (r : Fin m → Equiv.Perm (Fin n))
    (hr : Function.Injective fun i => (r i).support.card) :
    m ≤ Nat.card (ConjClasses (Equiv.Perm (Fin n))) := by
  classical
  have hinj : Function.Injective fun i => ConjClasses.mk (r i) := by
    intro i j hij
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hij)
    apply hr
    simp only [← hc, Equiv.Perm.card_support_conj]
  simpa using Nat.card_le_card_of_injective _ hinj

/-- The `5`-cycle `(0 1 2 3 4)`. -/
def fiveCycle : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

/-- The `5`-cycles `g` and `g²` are not conjugate by an even permutation. -/
theorem fiveCycle_not_conj : ∀ c : Equiv.Perm (Fin 5), Equiv.Perm.sign c = 1 →
    c * fiveCycle * c⁻¹ ≠ fiveCycle ^ 2 := by
  decide +kernel

/-- The alternating group `A_5` has at least five conjugacy classes: those of `1`, `(0 1)(2 3)`,
`(0 1 2)`, `g`, and `g²` for a `5`-cycle `g`. -/
theorem le_card_conjClasses_alt5 : 5 ≤ Nat.card (ConjClasses (alternatingGroup (Fin 5))) := by
  classical
  let rp : Fin 5 → Equiv.Perm (Fin 5) :=
    ![1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2, fiveCycle, fiveCycle ^ 2]
  have hsign : ∀ i, Equiv.Perm.sign (rp i) = 1 := by decide
  let r : Fin 5 → alternatingGroup (Fin 5) := fun i => ⟨rp i, hsign i⟩
  have hsupp : ∀ i j : Fin 5, (rp i).support.card = (rp j).support.card →
      i = j ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := by decide
  have hinj : Function.Injective fun i => ConjClasses.mk (r i) := by
    intro i j h
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
    have hc' : (c : Equiv.Perm (Fin 5)) * rp i * (c : Equiv.Perm (Fin 5))⁻¹ = rp j :=
      congrArg Subtype.val hc
    have hs : (rp i).support.card = (rp j).support.card := by
      rw [← hc', Equiv.Perm.card_support_conj]
    have hcs : Equiv.Perm.sign (c : Equiv.Perm (Fin 5)) = 1 := c.2
    rcases hsupp i j hs with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact absurd hc' (fiveCycle_not_conj _ hcs)
    · refine absurd ?_ (fiveCycle_not_conj (c : Equiv.Perm (Fin 5))⁻¹ (by rw [map_inv, hcs, inv_one]))
      change (c : Equiv.Perm (Fin 5)) * fiveCycle ^ 2 * (c : Equiv.Perm (Fin 5))⁻¹ = fiveCycle at hc'
      nth_rewrite 1 [← hc']
      group
  simpa using Nat.card_le_card_of_injective _ hinj

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.alternatingGroupAlgebraMultiplication 5 ℂ) ≤ 188 := by
  have hc := card_conjClasses_alt_le 5
  have hl : ((partGen 5 5 1).filter fun l : List ℕ => isEvenParts (l : Multiset ℕ)).length = 4 ∧
      ((partGen 5 5 1).filter fun l : List ℕ => splitsParts 5 (l : Multiset ℕ)).length = 1 := by
    decide
  have hk := le_card_conjClasses_alt5
  have hG : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]; rfl
  obtain ⟨c, hc1, hc2, hc0, hup⟩ :=
    algebraRank_complex_le (alternatingGroup (Fin 5)) 7 (by rw [hG]; norm_num)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, mmBound, ite_true, ite_false]
    at hc1 hc2 hup
  show algebraRank ℂ (MonoidAlgebra ℂ (alternatingGroup (Fin 5))) ≤ 188
  rcases (show c 7 = 0 ∨ c 7 = 1 by omega) with h7 | h7 <;>
    rcases (show c 6 = 0 ∨ c 6 = 1 by omega) with h6 | h6 <;>
    rcases (show c 5 = 0 ∨ c 5 = 1 ∨ c 5 = 2 by omega) with h5 | h5 | h5 <;>
    rcases (show c 4 = 0 ∨ c 4 = 1 ∨ c 4 = 2 ∨ c 4 = 3 by omega) with h4 | h4 | h4 | h4 <;>
    rw [h7, h6, h5, h4] at hc1 hc2 hup <;> omega

end AlternatingGroupAlgebras.R022135