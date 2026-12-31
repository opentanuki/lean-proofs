import Catalogue.GroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Complex.Basic
import Catalogue.SpecialLinearGroupsOverFiniteFields
import Mathlib.Algebra.Field.ZMod
import Catalogue.AlternatingGroupAlgebras
import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Standard.MonoidAlgebraBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import OpenTanuki.Standard.BlaeserRectangular
import OpenTanuki.RepresentationTheory.CharacterDegrees
import OpenTanuki.Algebra.SimpleRank
import Catalogue.SymmetricGroupAlgebras
import OpenTanuki.Standard.Strassen

namespace GroupAlgebras.R004170
open OpenTanuki Catalogue
open Module

universe u

/-- Let `A` be a finite-dimensional algebra over an algebraically closed field `K`, spanned by
finitely many elements `s_i` together with the commutators `xy - yx`. Then `A` has at most as many
maximal two-sided ideals as there are elements `s_i`: the traces of the matrix blocks of
`A / J(A)` are independent linear forms that vanish on commutators. -/
theorem card_maximalTwoSidedIdeal_le (K : Type*) [Field K] [IsAlgClosed K] (A : Type u) [Ring A]
    [Algebra K A] [FiniteDimensional K A] {ι : Type*} [Fintype ι] (s : ι → A)
    (hs : Submodule.span K (Set.range s) ⊔
      Submodule.span K {z : A | ∃ x y : A, z = x * y - y * x} = ⊤) :
    Nat.card (MaximalTwoSidedIdeal A) ≤ Fintype.card ι := by
  classical
  have : IsArtinianRing A := isArtinian_of_tower K (inferInstance : IsArtinian K A)
  let I := Ring.jacobson A
  have hI : IsNilpotent I := IsSemiprimaryRing.isNilpotent
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (A ⧸ I)
  have hn : Nat.card (MaximalTwoSidedIdeal A) = n := by
    let E := e.toRingEquiv.mapTwoSidedIdeal
    let eq := E.toEquiv.subtypeEquiv (fun J => (E.isCoatom_iff J).symm)
    let equiv := (maximalTwoSidedIdealPiEquiv
      (fun i => Matrix (Fin (d i)) (Fin (d i)) K)).trans eq.symm
    rw [← Nat.card_congr (maximalTwoSidedIdealQuotientEquiv I hI), ← Nat.card_congr equiv,
      Nat.card_fin]
  let π : A →ₐ[K] (∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :=
    e.toAlgHom.comp (Ideal.Quotient.mkₐ K I)
  have hπ : Function.Surjective π := e.surjective.comp (Ideal.Quotient.mkₐ_surjective K I)
  let L : A →ₗ[K] (Fin n → K) := LinearMap.pi fun i =>
    (Matrix.traceLinearMap (Fin (d i)) K K) ∘ₗ (LinearMap.proj i) ∘ₗ π.toLinearMap
  have hL : ∀ a i, L a i = Matrix.trace (π a i) := fun _ _ => rfl
  have hcomm : Submodule.span K {z : A | ∃ x y : A, z = x * y - y * x} ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro z ⟨x, y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    funext i
    rw [hL, map_sub, map_mul, map_mul, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, Matrix.trace_sub,
      Matrix.trace_mul_comm, sub_self, Pi.zero_apply]
  have hsurj : Function.Surjective L := by
    intro v
    obtain ⟨a, ha⟩ := hπ (fun i => Matrix.single (⟨0, Nat.pos_of_ne_zero (hd i).out⟩ : Fin (d i))
      (⟨0, Nat.pos_of_ne_zero (hd i).out⟩ : Fin (d i)) (v i))
    refine ⟨a, funext fun i => ?_⟩
    rw [hL, ha, Matrix.trace_single_eq_same]
  have htop : (⊤ : Submodule K (Fin n → K)) ≤ Submodule.span K (Set.range (L ∘ s)) := by
    intro v _
    obtain ⟨a, rfl⟩ := hsurj v
    have ha : a ∈ Submodule.span K (Set.range s) ⊔
        Submodule.span K {z : A | ∃ x y : A, z = x * y - y * x} := by
      rw [hs]; exact Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    rw [map_add, LinearMap.mem_ker.mp (hcomm hy), add_zero]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin := Submodule.finrank_mono htop
  rw [finrank_top, Module.finrank_fin_fun] at hfin
  rw [hn]
  exact hfin.trans (finrank_range_le_card (R := K) (L ∘ s))

/-- Over an algebraically closed field, the group algebra of a finite group `G` has at most
`k(G)` maximal two-sided ideals, because `e_g - e_{hgh⁻¹}` is a commutator. -/
theorem card_maximalTwoSidedIdeal_monoidAlgebra_le (K : Type*) [Field K] [IsAlgClosed K]
    (G : Type*) [Group G] [Fintype G] :
    Nat.card (MaximalTwoSidedIdeal (MonoidAlgebra K G)) ≤ Nat.card (ConjClasses G) := by
  classical
  let r : ConjClasses G → G := fun c => (ConjClasses.mk_surjective c).choose
  have hr : ∀ c, ConjClasses.mk (r c) = c := fun c => (ConjClasses.mk_surjective c).choose_spec
  let s : ConjClasses G → MonoidAlgebra K G := fun c => MonoidAlgebra.single (r c) 1
  refine (card_maximalTwoSidedIdeal_le K (MonoidAlgebra K G) s ?_).trans_eq
    Nat.card_eq_fintype_card.symm
  refine top_unique ?_
  rw [← (MonoidAlgebra.basis G K).span_eq, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  rw [MonoidAlgebra.basis_apply]
  have hc : IsConj (r (ConjClasses.mk g)) g :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (hr (ConjClasses.mk g))
  obtain ⟨h, hh⟩ := isConj_iff.mp hc
  have hdec : MonoidAlgebra.single g (1 : K) = s (ConjClasses.mk g) +
      (MonoidAlgebra.single (h * r (ConjClasses.mk g)) 1 * MonoidAlgebra.single h⁻¹ 1 -
        MonoidAlgebra.single h⁻¹ 1 * MonoidAlgebra.single (h * r (ConjClasses.mk g)) 1) := by
    simp only [s, MonoidAlgebra.single_mul_single, mul_one, inv_mul_cancel_left, hh]
    abel
  rw [SetLike.mem_coe, hdec]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, _, rfl⟩)

/-- A field extension does not raise the rank of a group algebra. -/
theorem algebraRank_monoidAlgebra_map_le (F K : Type*) [Field F] [Field K] [Algebra F K]
    (G : Type*) [Group G] [Fintype G] :
    algebraRank K (MonoidAlgebra K G) ≤ algebraRank F (MonoidAlgebra F G) := by
  classical
  let e := Fintype.equivFin G
  rw [algebraRank_monoidAlgebra_eq K e, algebraRank_monoidAlgebra_eq F e]
  have h := tensorRank_map_le (algebraMap F K) (Tensor.groupAlgebra e : Tensor _ _ _ F)
  convert h using 2
  funext i j o
  simp only [Tensor.groupAlgebra, Tensor.twistedGroup]
  split_ifs <;> simp

/-- Over every field `F`, the group algebra of a finite group `G` has rank at least
`2|G| - k(G)`. -/
theorem two_mul_card_sub_le_algebraRank (F : Type*) [Field F] (G : Type*) [Group G] [Fintype G] :
    2 * Nat.card G - Nat.card (ConjClasses G) ≤ algebraRank F (MonoidAlgebra F G) := by
  have h1 := algebraRank_alderStrassen (AlgebraicClosure F) (MonoidAlgebra (AlgebraicClosure F) G)
  rw [finrank_monoidAlgebra] at h1
  have h2 := card_maximalTwoSidedIdeal_monoidAlgebra_le (AlgebraicClosure F) G
  have h3 := algebraRank_monoidAlgebra_map_le F (AlgebraicClosure F) G
  omega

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

/-- Splitting off the first factor of a finite product next to a further factor `B`. -/
def piSuccProdEquiv (F : Type*) [Field F] {n : ℕ} (A : Fin (n + 1) → Type u)
    [∀ i, Ring (A i)] [∀ i, Algebra F (A i)] (B : Type u) [Ring B] [Algebra F B] :
    ((∀ i, A i) × B) ≃ₐ[F] A 0 × ((∀ i : Fin n, A i.succ) × B) where
  toFun x := (x.1 0, (Fin.tail x.1, x.2))
  invFun x := (Fin.cons x.1 x.2.1, x.2.2)
  left_inv x := Prod.ext (Fin.cons_self_tail x.1) rfl
  right_inv x := Prod.ext (Fin.cons_zero x.1 x.2.1) (Prod.ext (Fin.tail_cons x.1 x.2.1) rfl)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Simple factors next to an algebra `B` each add at least twice their dimension minus one to
the rank of `B`. -/
theorem algebraRank_add_sum_simple_le (F : Type*) [Field F] {n : ℕ} (A : Fin n → Type u)
    [∀ i, Ring (A i)] [∀ i, Algebra F (A i)] [∀ i, Module.Finite F (A i)]
    [∀ i, IsSimpleRing (A i)] (B : Type u) [Ring B] [Algebra F B] [Module.Finite F B] :
    algebraRank F B + ∑ i, (2 * finrank F (A i) - 1) ≤ algebraRank F ((∀ i, A i) × B) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    let e : ((∀ i : Fin 0, A i) × B) ≃ₐ[F] B := AlgEquiv.uniqueProd
    exact (algebraRank_congr e.toLinearEquiv (map_mul e)).le
  | succ n ih =>
    let e := piSuccProdEquiv F A B
    rw [Fin.sum_univ_succ, ← algebraRank_congr e.toLinearEquiv (map_mul e)]
    have ha := algebraRank_prod_simple_add_le F ((∀ i : Fin n, A i.succ) × B) (A := A 0)
    have hb := ih (fun i : Fin n => A i.succ)
    omega

/-- Over `ℂ`, a group algebra whose Wedderburn decomposition has a block of size at least three
has rank at least `2|G| - k(G) + 2`, by Bläser's bound for that block; otherwise all blocks have
size one or two. -/
theorem le_algebraRank_complex (G : Type) [Group G] [Fintype G] (K₀ V : ℕ)
    (hk : Nat.card (ConjClasses G) ≤ K₀) (hV1 : V + K₀ ≤ 2 * Nat.card G + 2)
    (hV2 : ∀ t m : ℕ, t ≤ K₀ → Nat.card G = t + 3 * m → m ≤ t → V + t ≤ 2 * Nat.card G) :
    V ≤ algebraRank ℂ (MonoidAlgebra ℂ G) := by
  classical
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨t, d, e, -, hd, hsum, -, -, -⟩ := exists_monoidAlgebra_fourier ℂ G
  have ht : t = Nat.card (ConjClasses G) :=
    RepresentationTheory.card_blocks_eq_card_conjClasses e (fun i => Nat.pos_of_ne_zero (hd i).out)
  have hAS := two_mul_card_sub_le_algebraRank ℂ G
  have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  by_cases hbig : ∃ j, 3 ≤ d j
  · obtain ⟨j, hj⟩ := hbig
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by have := j.2; omega⟩
    let τ : Equiv.Perm (Fin (s + 1)) := Equiv.swap 0 j
    let M : Fin (s + 1) → Type := fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ
    let M' : Fin (s + 1) → Type := fun i => Matrix (Fin (d (τ i))) (Fin (d (τ i))) ℂ
    let e₁ : (∀ i, M i) ≃ₐ[ℂ] (∀ i, M' i) :=
      AlgEquiv.piCongrLeft' ℂ M τ.symm
    let e₂ : (∀ i, M' i) ≃ₐ[ℂ] ((∀ i : Fin s, M' i.succ) × M' 0) :=
      { toFun := fun x => (Fin.tail x, x 0)
        invFun := fun x => Fin.cons x.2 x.1
        left_inv := fun x => Fin.cons_self_tail x
        right_inv := fun x => Prod.ext (Fin.tail_cons x.2 x.1) (Fin.cons_zero x.2 x.1)
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    let E := (e.trans e₁).trans e₂
    have hR := algebraRank_add_sum_simple_le ℂ (fun i : Fin s => M' i.succ) (M' 0)
    rw [algebraRank_congr E.toLinearEquiv (map_mul E)] at hR
    have hτ0 : τ 0 = j := Equiv.swap_apply_left 0 j
    have hM0 : algebraRank ℂ (M' 0) = tensorRank (Tensor.matMul (d (τ 0)) (d (τ 0)) (d (τ 0)) :
        Tensor _ _ _ ℂ) := algebraRank_matrix_eq ℂ _
    have hB := tensorRank_matMul_blaeser_rectangular ℂ (d (τ 0)) (d (τ 0)) (by rw [hτ0]; exact hj)
      le_rfl
    have hdim : ∀ i : Fin (s + 1), finrank ℂ (M' i) = d (τ i) ^ 2 := fun i => by
      simp only [M', Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, pow_two]
    have hsum' : ∑ i : Fin (s + 1), d i ^ 2 = d (τ 0) ^ 2 + ∑ i : Fin s, d (τ i.succ) ^ 2 := by
      rw [← Fin.sum_univ_succ (f := fun i => d (τ i) ^ 2)]
      exact (Equiv.sum_comp τ (fun i => d i ^ 2)).symm
    have hpos : ∀ i : Fin s, 1 ≤ d (τ i.succ) ^ 2 := fun i =>
      Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (hd _).out)
    have hsub : ∑ i : Fin s, (2 * finrank ℂ (M' i.succ) - 1) + s =
        2 * ∑ i : Fin s, d (τ i.succ) ^ 2 := by
      simp only [hdim]
      rw [Finset.mul_sum]
      have : ∀ i : Fin s, 2 * d (τ i.succ) ^ 2 - 1 + 1 = 2 * d (τ i.succ) ^ 2 := fun i => by
        have := hpos i; omega
      calc ∑ i : Fin s, (2 * d (τ i.succ) ^ 2 - 1) + s
          = ∑ i : Fin s, (2 * d (τ i.succ) ^ 2 - 1 + 1) := by
            rw [Finset.sum_add_distrib]; simp
        _ = ∑ i : Fin s, 2 * d (τ i.succ) ^ 2 := Finset.sum_congr rfl fun i _ => this i
    have hdj : 3 ≤ d (τ 0) := by rw [hτ0]; exact hj
    have hsq : d (τ 0) ^ 2 = d (τ 0) * d (τ 0) := pow_two _
    rw [hsum'] at hsum
    have hB' : 2 * d (τ 0) ^ 2 + 2 * d (τ 0) - d (τ 0) - 2 ≤ algebraRank ℂ (M' 0) := by
      rw [hM0, hsq]; exact hB
    clear hB hM0
    generalize d (τ 0) ^ 2 = X at hB' hsum
    omega
  · simp only [not_exists, not_le] at hbig
    have hd12 : ∀ i, d i ^ 2 = 1 + 3 * (if d i = 2 then 1 else 0) := fun i => by
      have h1 := Nat.pos_of_ne_zero (hd i).out
      have h2 := hbig i
      rcases (show d i = 1 ∨ d i = 2 by omega) with h | h <;> simp [h]
    have hs : Fintype.card G = t + 3 * (Finset.univ.filter fun i => d i = 2).card := by
      rw [hsum, Finset.sum_congr rfl fun i _ => hd12 i, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_boole]
      simp
    have hm := Finset.card_filter_le (Finset.univ : Finset (Fin t)) fun i => d i = 2
    rw [Finset.card_univ, Fintype.card_fin] at hm
    have := hV2 t _ (ht ▸ hk) (hG.trans hs) hm
    omega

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

/-- Upper bounds for the rank of `d × d` matrix multiplication: `1`, `7`, `23`, and `d⁴`. -/
def mmBound (d : ℕ) : ℕ := if d = 1 then 1 else if d = 2 then 7 else if d = 3 then 23 else d ^ 4

theorem tensorRank_matMul_le_mmBound (d : ℕ) :
    tensorRank (Tensor.matMul d d d : Tensor _ _ _ ℂ) ≤ mmBound d := by
  unfold mmBound
  split_ifs with h1 h2 h3
  · subst h1; exact tensorRank_le_mul_left _
  · subst h2; exact tensorRank_matMul_two_le
  · subst h3; exact tensorRank_matMul_three_le ℂ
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

/-- The lower bound with a lower bound on the class number. -/
theorem le_algebraRank_complex' (G : Type) [Group G] [Fintype G] (K₁ K₀ V : ℕ)
    (hk1 : K₁ ≤ Nat.card (ConjClasses G)) (hk : Nat.card (ConjClasses G) ≤ K₀) (hV1 : V + K₀ ≤ 2 * Nat.card G + 2)
    (hV2 : ∀ t m : ℕ, K₁ ≤ t → t ≤ K₀ → Nat.card G = t + 3 * m → m ≤ t → V + t ≤ 2 * Nat.card G) :
    V ≤ algebraRank ℂ (MonoidAlgebra ℂ G) := by
  classical
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨t, d, e, -, hd, hsum, -, -, -⟩ := exists_monoidAlgebra_fourier ℂ G
  have ht : t = Nat.card (ConjClasses G) :=
    RepresentationTheory.card_blocks_eq_card_conjClasses e (fun i => Nat.pos_of_ne_zero (hd i).out)
  have hAS := two_mul_card_sub_le_algebraRank ℂ G
  have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  by_cases hbig : ∃ j, 3 ≤ d j
  · obtain ⟨j, hj⟩ := hbig
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by have := j.2; omega⟩
    let τ : Equiv.Perm (Fin (s + 1)) := Equiv.swap 0 j
    let M : Fin (s + 1) → Type := fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ
    let M' : Fin (s + 1) → Type := fun i => Matrix (Fin (d (τ i))) (Fin (d (τ i))) ℂ
    let e₁ : (∀ i, M i) ≃ₐ[ℂ] (∀ i, M' i) :=
      AlgEquiv.piCongrLeft' ℂ M τ.symm
    let e₂ : (∀ i, M' i) ≃ₐ[ℂ] ((∀ i : Fin s, M' i.succ) × M' 0) :=
      { toFun := fun x => (Fin.tail x, x 0)
        invFun := fun x => Fin.cons x.2 x.1
        left_inv := fun x => Fin.cons_self_tail x
        right_inv := fun x => Prod.ext (Fin.tail_cons x.2 x.1) (Fin.cons_zero x.2 x.1)
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    let E := (e.trans e₁).trans e₂
    have hR := algebraRank_add_sum_simple_le ℂ (fun i : Fin s => M' i.succ) (M' 0)
    rw [algebraRank_congr E.toLinearEquiv (map_mul E)] at hR
    have hτ0 : τ 0 = j := Equiv.swap_apply_left 0 j
    have hM0 : algebraRank ℂ (M' 0) = tensorRank (Tensor.matMul (d (τ 0)) (d (τ 0)) (d (τ 0)) :
        Tensor _ _ _ ℂ) := algebraRank_matrix_eq ℂ _
    have hB := tensorRank_matMul_blaeser_rectangular ℂ (d (τ 0)) (d (τ 0)) (by rw [hτ0]; exact hj)
      le_rfl
    have hdim : ∀ i : Fin (s + 1), finrank ℂ (M' i) = d (τ i) ^ 2 := fun i => by
      simp only [M', Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, pow_two]
    have hsum' : ∑ i : Fin (s + 1), d i ^ 2 = d (τ 0) ^ 2 + ∑ i : Fin s, d (τ i.succ) ^ 2 := by
      rw [← Fin.sum_univ_succ (f := fun i => d (τ i) ^ 2)]
      exact (Equiv.sum_comp τ (fun i => d i ^ 2)).symm
    have hpos : ∀ i : Fin s, 1 ≤ d (τ i.succ) ^ 2 := fun i =>
      Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (hd _).out)
    have hsub : ∑ i : Fin s, (2 * finrank ℂ (M' i.succ) - 1) + s =
        2 * ∑ i : Fin s, d (τ i.succ) ^ 2 := by
      simp only [hdim]
      rw [Finset.mul_sum]
      have : ∀ i : Fin s, 2 * d (τ i.succ) ^ 2 - 1 + 1 = 2 * d (τ i.succ) ^ 2 := fun i => by
        have := hpos i; omega
      calc ∑ i : Fin s, (2 * d (τ i.succ) ^ 2 - 1) + s
          = ∑ i : Fin s, (2 * d (τ i.succ) ^ 2 - 1 + 1) := by
            rw [Finset.sum_add_distrib]; simp
        _ = ∑ i : Fin s, 2 * d (τ i.succ) ^ 2 := Finset.sum_congr rfl fun i _ => this i
    have hdj : 3 ≤ d (τ 0) := by rw [hτ0]; exact hj
    have hsq : d (τ 0) ^ 2 = d (τ 0) * d (τ 0) := pow_two _
    rw [hsum'] at hsum
    have hB' : 2 * d (τ 0) ^ 2 + 2 * d (τ 0) - d (τ 0) - 2 ≤ algebraRank ℂ (M' 0) := by
      rw [hM0, hsq]; exact hB
    clear hB hM0
    generalize d (τ 0) ^ 2 = X at hB' hsum
    omega
  · simp only [not_exists, not_le] at hbig
    have hd12 : ∀ i, d i ^ 2 = 1 + 3 * (if d i = 2 then 1 else 0) := fun i => by
      have h1 := Nat.pos_of_ne_zero (hd i).out
      have h2 := hbig i
      rcases (show d i = 1 ∨ d i = 2 by omega) with h | h <;> simp [h]
    have hs : Fintype.card G = t + 3 * (Finset.univ.filter fun i => d i = 2).card := by
      rw [hsum, Finset.sum_congr rfl fun i _ => hd12 i, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_boole]
      simp
    have hm := Finset.card_filter_le (Finset.univ : Finset (Fin t)) fun i => d i = 2
    rw [Finset.card_univ, Fintype.card_fin] at hm
    have := hV2 t _ (ht ▸ hk1) (ht ▸ hk) (hG.trans hs) hm
    omega

/-- Elements that no conjugation sends to one another lie in distinct conjugacy classes. -/
theorem le_card_conjClasses_of_not_conj {G : Type*} [Group G] [Finite G] {m : ℕ} (r : Fin m → G)
    (hr : ∀ i j, i ≠ j → ∀ c : G, c * r i * c⁻¹ ≠ r j) : m ≤ Nat.card (ConjClasses G) := by
  have hinj : Function.Injective fun i => ConjClasses.mk (r i) := by
    intro i j hij
    by_contra hne
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hij)
    exact hr i j hne c hc
  simpa using Nat.card_le_card_of_injective _ hinj

/-- Every element is conjugate to one of the listed elements. -/
theorem card_conjClasses_le_of_reps {G : Type*} [Group G] [Finite G] {m : ℕ} (r : Fin m → G)
    (hr : ∀ g : G, ∃ i, ∃ c : G, c * r i * c⁻¹ = g) : Nat.card (ConjClasses G) ≤ m := by
  have hs : Function.Surjective fun i => ConjClasses.mk (r i) := by
    intro x
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
    obtain ⟨i, c, hc⟩ := hr g
    exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨c, hc⟩)⟩
  simpa using Nat.card_le_card_of_surjective _ hs

theorem hk_le : Nat.card (ConjClasses (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) ≤ 7 :=
  card_conjClasses_le_of_reps (G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) (![⟨!![1, 0; 0, 1], by decide⟩, ⟨!![2, 0; 0, 2], by decide⟩, ⟨!![0, 1; 2, 0], by decide⟩, ⟨!![1, 1; 0, 1], by decide⟩, ⟨!![1, 2; 0, 1], by decide⟩, ⟨!![2, 2; 0, 2], by decide⟩, ⟨!![2, 1; 0, 2], by decide⟩] : Fin 7 → Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) (by decide)

theorem hk_ge : 7 ≤ Nat.card (ConjClasses (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) :=
  le_card_conjClasses_of_not_conj (G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) (![⟨!![1, 0; 0, 1], by decide⟩, ⟨!![2, 0; 0, 2], by decide⟩, ⟨!![0, 1; 2, 0], by decide⟩, ⟨!![1, 1; 0, 1], by decide⟩, ⟨!![1, 2; 0, 1], by decide⟩, ⟨!![2, 2; 0, 2], by decide⟩, ⟨!![2, 1; 0, 2], by decide⟩] : Fin 7 → Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) (by decide)

theorem hG : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  rw [Nat.card_eq_fintype_card]
  rfl
theorem rank_le : algebraRank ℂ (MonoidAlgebra ℂ (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) ≤ 47 := by
  obtain ⟨c, hc1, hc2, hc0, hup⟩ := algebraRank_complex_le (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) 4 (by rw [hG]; norm_num)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, mmBound, ite_true, ite_false] at hc1 hc2 hup
  have := hk_le
  have := hk_ge
  rw [hG] at hc2
  rcases (show c 4 = 0 ∨ c 4 = 1 by omega) with h4 | h4 <;>
    rcases (show c 3 = 0 ∨ c 3 = 1 ∨ c 3 = 2 by omega) with h3 | h3 | h3 <;>
    rw [h4, h3] at hc1 hc2 hup <;> omega

theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.groupAlgebraMultiplication (Catalogue.SpecialLinearGroupsOverFiniteFields 2 (ZMod 3)) ℂ)) ≤ 47 := by
  exact (quadraticComplexity_bilinearPolynomials_le_bilinearRank _).trans rank_le

end GroupAlgebras.R004170