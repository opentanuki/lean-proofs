import Catalogue.GroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.SymmetricGroups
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
import OpenTanuki.Algebra.LocalRank
import Mathlib.Tactic.NoncommRing
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.CharP.Algebra
import OpenTanuki.Structures.MagmaAlgebra
import OpenTanuki.Catalogue.StructuredMatMul
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructureConstants

namespace GroupAlgebras.R003408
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

/-- Let `A` be a finite-dimensional algebra over an algebraically closed field `K`, and let `W` be a
subspace on which the trace of every matrix representation of `A` vanishes. If `A` is spanned by
`W` and finitely many elements `s_i`, then `A` has at most as many maximal two-sided ideals as
there are elements `s_i`. -/
theorem card_maximalTwoSidedIdeal_le_of_trace (K : Type*) [Field K] [IsAlgClosed K]
    (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A] {ι : Type*} [Fintype ι]
    (s : ι → A) (W : Submodule K A)
    (hW : ∀ (d : ℕ) (φ : A →ₐ[K] Matrix (Fin d) (Fin d) K), ∀ w ∈ W, Matrix.trace (φ w) = 0)
    (hs : Submodule.span K (Set.range s) ⊔ W = ⊤) :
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
  have hWL : W ≤ LinearMap.ker L := by
    intro w hw
    rw [LinearMap.mem_ker]
    funext i
    rw [hL]
    exact hW (d i) ((Pi.evalAlgHom K (fun i => Matrix (Fin (d i)) (Fin (d i)) K) i).comp π) w hw
  have hsurj : Function.Surjective L := by
    intro v
    obtain ⟨a, ha⟩ := hπ (fun i => Matrix.single (⟨0, Nat.pos_of_ne_zero (hd i).out⟩ : Fin (d i))
      (⟨0, Nat.pos_of_ne_zero (hd i).out⟩ : Fin (d i)) (v i))
    refine ⟨a, funext fun i => ?_⟩
    rw [hL, ha, Matrix.trace_single_eq_same]
  have htop : (⊤ : Submodule K (Fin n → K)) ≤ Submodule.span K (Set.range (L ∘ s)) := by
    intro v _
    obtain ⟨a, rfl⟩ := hsurj v
    have ha : a ∈ Submodule.span K (Set.range s) ⊔ W := by
      rw [hs]; exact Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    rw [map_add, LinearMap.mem_ker.mp (hWL hy), add_zero]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin := Submodule.finrank_mono htop
  rw [finrank_top, Module.finrank_fin_fun] at hfin
  rw [hn]
  exact hfin.trans (finrank_range_le_card (R := K) (L ∘ s))



/-! The Alder–Strassen bound for the number of products of quadratic algorithms and of
straight-line programs that compute the multiplication of a finite-dimensional associative
algebra `A` over a field: at least `2 dim A - t`, where `t` is the number of maximal two-sided
ideals of `A`.

For the coordinate polynomials of a bilinear map the two counts agree: the quadratic part of a
program's values is spanned by one product of linear forms per multiplication. A quadratic
algorithm for a bilinear map `f : M → N → P` writes `f x y` as a linear combination of products
`u t (x, y) * v t (x, y)` of linear forms on `M × N`; for forms of degree two an identity of
functions is an identity of polynomials, so no coordinates are needed.

The proof follows the rank argument with linear forms in both inputs together. A product dies on
a subspace `L` of `M × N` when one of its factors vanishes there. Cutting a subspace by the kernel
of a factor that does not vanish on a target subspace `J` kills one product and lowers the
dimension by one; repeating this until every surviving factor vanishes on `L ∩ J` keeps
`L + J` fixed. Substituting `L` for the inputs then drops the killed products. Every test of
the surviving products uses two points of `L`, where the killed products vanish in the polar
identity `f x y' + f x' y = ∑ t, (u t z * v t z' + u t z' * v t z) • c t`. A nilpotent two-sided
ideal `I` removes `2 dim I` products, and a simple factor `S` of a product `S × B` removes
`2 dim S - 1` of them. -/

section L3
open OpenTanuki

open Finset Module MvPolynomial StraightLine

/-! ### Programs and quadratic algorithms for bilinear maps -/

section Equality

variable {R : Type*} [CommRing R] {m n k : ℕ}

/-- A straight-line program for the coordinate polynomials of a tensor gives a quadratic
algorithm with as many products. -/
theorem Tensor.quadraticComplexity_le_multiplicativeComplexity (T : Tensor m n k R) :
    quadraticComplexity T.bilinearPolynomial ≤ multiplicativeComplexity T.bilinearPolynomial := by
  obtain ⟨l, P, outs, hP, hc⟩ :=
    (Nat.sInf_mem (T.exists_computableWithin_bilinearPolynomial Costs.multiplicative) :
      ComputableWithin Costs.multiplicative T.bilinearPolynomial
        (multiplicativeComplexity T.bilinearPolynomial))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  refine (quadraticComplexity_le ⟨a, b, ha, hb, fun o => ?_⟩).trans hc
  have h := hspan (outs o)
  rwa [hP o, homogeneousComponent_eq_self (T.bilinearPolynomial_isHomogeneous o)] at h

/-- For the coordinate polynomials of a tensor, straight-line programs and quadratic algorithms
need the same number of products. -/
theorem Tensor.multiplicativeComplexity_eq_quadraticComplexity (T : Tensor m n k R) :
    multiplicativeComplexity T.bilinearPolynomial = quadraticComplexity T.bilinearPolynomial :=
  le_antisymm T.multiplicativeComplexity_le_quadraticComplexity
    (Tensor.quadraticComplexity_le_multiplicativeComplexity T)

variable [StrongRankCondition R] {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup P] [Module R P] [Module.Free R M] [Module.Finite R M]
  [Module.Free R N] [Module.Finite R N] [Module.Free R P] [Module.Finite R P]

/-- For a bilinear map, straight-line programs and quadratic algorithms need the same number of
products. -/
theorem multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity
    (f : M →ₗ[R] N →ₗ[R] P) :
    multiplicativeComplexity (bilinearPolynomials f) = quadraticComplexity (bilinearPolynomials f) :=
  Tensor.multiplicativeComplexity_eq_quadraticComplexity _

end Equality

section Forms

variable {F : Type*} [Field F]
variable {M N P M' N' P' : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [AddCommGroup M'] [Module F M'] [AddCommGroup N'] [Module F N']
  [AddCommGroup P'] [Module F P']

/-- Some quadratic algorithm with `r` products computes `f`: `f x y` is a linear combination of
products of two linear forms in `(x, y)`. -/
def QuadraticAlgorithmWithin (f : M →ₗ[F] N →ₗ[F] P) (r : ℕ) : Prop :=
  ∃ (u v : Fin r → (M × N) →ₗ[F] F) (c : Fin r → P),
    ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t

/-- A quadratic algorithm may index its products by any finite set. -/
theorem quadraticAlgorithmWithin_of_finset {f : M →ₗ[F] N →ₗ[F] P} {ι : Type*} (s : Finset ι)
    (u v : ι → (M × N) →ₗ[F] F) (c : ι → P)
    (h : ∀ x y, f x y = ∑ t ∈ s, (u t (x, y) * v t (x, y)) • c t) :
    QuadraticAlgorithmWithin f s.card := by
  refine ⟨fun i => u (s.equivFin.symm i), fun i => v (s.equivFin.symm i),
    fun i => c (s.equivFin.symm i), fun x y => ?_⟩
  rw [h x y, ← sum_coe_sort s]
  exact (Fintype.sum_equiv s.equivFin.symm _ _ fun _ => rfl).symm

/-- The polar identity of a quadratic algorithm. -/
theorem polar_of_quadraticAlgorithm {f : M →ₗ[F] N →ₗ[F] P} {r : ℕ}
    {u v : Fin r → (M × N) →ₗ[F] F} {c : Fin r → P}
    (h : ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t) (z z' : M × N) :
    f z.1 z'.2 + f z'.1 z.2 = ∑ t, (u t z * v t z' + u t z' * v t z) • c t := by
  calc f z.1 z'.2 + f z'.1 z.2 = f (z.1 + z'.1) (z.2 + z'.2) - f z.1 z.2 - f z'.1 z'.2 := by
        simp only [map_add, LinearMap.add_apply]
        abel
    _ = ∑ t, (u t (z + z') * v t (z + z')) • c t - ∑ t, (u t z * v t z) • c t -
          ∑ t, (u t z' * v t z') • c t := by
        rw [h (z.1 + z'.1) (z.2 + z'.2), h z.1 z.2, h z'.1 z'.2]
        rfl
    _ = ∑ t, (u t z * v t z' + u t z' * v t z) • c t := by
        rw [← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun t _ => ?_
        rw [← sub_smul, ← sub_smul, map_add, map_add]
        congr 1
        ring

/-- Substituting linear forms in new inputs for the inputs and applying a linear map to the
output keeps a quadratic algorithm, and the products whose factor vanishes after the
substitution or whose output is killed drop out. -/
theorem QuadraticAlgorithmWithin.of_kill {f : M →ₗ[F] N →ₗ[F] P} {r : ℕ}
    {u v : Fin r → (M × N) →ₗ[F] F} {c : Fin r → P}
    (h : ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t) {f' : M' →ₗ[F] N' →ₗ[F] P'}
    (σ : M' × N' →ₗ[F] M × N) (π : P →ₗ[F] P')
    (hf : ∀ x y, f' x y = π (f (σ (x, y)).1 (σ (x, y)).2)) (K : Finset (Fin r))
    (hK : ∀ t ∈ K, (∀ z, u t (σ z) = 0) ∨ (∀ z, v t (σ z) = 0) ∨ π (c t) = 0) :
    QuadraticAlgorithmWithin f' (r - K.card) := by
  classical
  have hcard : Kᶜ.card = r - K.card := by rw [card_compl, Fintype.card_fin]
  rw [← hcard]
  refine quadraticAlgorithmWithin_of_finset Kᶜ (fun t => (u t).comp σ) (fun t => (v t).comp σ)
    (fun t => π (c t)) fun x y => ?_
  rw [hf, h, map_sum]
  simp only [map_smul, LinearMap.comp_apply]
  symm
  refine sum_subset (subset_univ _) fun t _ ht => ?_
  rw [mem_compl, not_not] at ht
  rcases hK t ht with h0 | h0 | h0
  · rw [h0, zero_mul, zero_smul]
  · rw [h0, mul_zero, zero_smul]
  · rw [h0, smul_zero]

/-- The coordinates of a bilinear map in bases. -/
private theorem repr_apply_eq_sum {m n k : ℕ} (bM : Basis (Fin m) F M) (bN : Basis (Fin n) F N)
    (bP : Basis (Fin k) F P) (f : M →ₗ[F] N →ₗ[F] P) (x : M) (y : N) (o : Fin k) :
    bP.repr (f x y) o =
      ∑ i, ∑ j, bilinearTensor bM bN bP f i j o * bM.repr x i * bN.repr y j := by
  conv_lhs => rw [← bM.sum_repr x, ← bN.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bilinearTensor,
    Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- A quadratic algorithm for the coordinate polynomials of a bilinear map in any bases is a
quadratic algorithm for the map. -/
theorem quadraticAlgorithmWithin_of_quadraticWithin {m n k r : ℕ} (bM : Basis (Fin m) F M)
    (bN : Basis (Fin n) F N) (bP : Basis (Fin k) F P) (f : M →ₗ[F] N →ₗ[F] P)
    (h : QuadraticWithin (bilinearTensor bM bN bP f).bilinearPolynomial r) :
    QuadraticAlgorithmWithin f r := by
  classical
  obtain ⟨a, b, ha, hb, hspan⟩ := h
  have hlin (p : MvPolynomial (Fin (m + n)) F) (hp : p.IsHomogeneous 1) :
      ∃ g : Fin (m + n) → F, ∑ i, g i • X i = p := by
    apply (Submodule.mem_span_range_iff_exists_fun F).mp
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hp
  choose α hα using fun t => hlin (a t) (ha t)
  choose β hβ using fun t => hlin (b t) (hb t)
  choose lam hlam using fun o => (Submodule.mem_span_range_iff_exists_fun F).mp (hspan o)
  let coord : Fin (m + n) → (M × N) →ₗ[F] F :=
    Fin.append (fun i => (bM.coord i).comp (LinearMap.fst F M N))
      (fun j => (bN.coord j).comp (LinearMap.snd F M N))
  let pt : M × N → Fin (m + n) → F := fun z => Fin.append (fun i => bM.repr z.1 i)
    (fun j => bN.repr z.2 j)
  have hcoord (z : M × N) (i : Fin (m + n)) : coord i z = pt z i := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [coord, pt]
    · simp [coord, pt]
  have hev (g : Fin (m + n) → F) (z : M × N) :
      eval (pt z) (∑ i, g i • X i) = (∑ i, g i • coord i) z := by
    simp only [map_sum, smul_eval, eval_X, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, hcoord]
  let T := bilinearTensor bM bN bP f
  have hT (x : M) (y : N) (o : Fin k) : eval (pt (x, y)) (T.bilinearPolynomial o) =
      bP.repr (f x y) o := by
    rw [Tensor.bilinearPolynomial_eq_sum, repr_apply_eq_sum bM bN bP f x y o]
    simp only [map_sum, map_mul, smul_eval, eval_X, pt, Fin.append_left, Fin.append_right]
    rfl
  refine ⟨fun t => ∑ i, α t i • coord i, fun t => ∑ i, β t i • coord i,
    fun t => ∑ o, lam o t • bP o, fun x y => ?_⟩
  have heval (o : Fin k) : ∑ t, lam o t * ((∑ i, α t i • coord i) (x, y) *
      (∑ i, β t i • coord i) (x, y)) = bP.repr (f x y) o := by
    rw [← hT x y o, ← hlam o]
    simp only [map_sum, smul_eval, map_mul, ← hα, ← hβ, hev]
  calc f x y = ∑ o, bP.repr (f x y) o • bP o := (bP.sum_repr _).symm
    _ = ∑ o, (∑ t, lam o t * ((∑ i, α t i • coord i) (x, y) *
          (∑ i, β t i • coord i) (x, y))) • bP o := by
        refine sum_congr rfl fun o _ => ?_
        rw [heval o]
    _ = _ := by
        simp only [sum_smul, smul_sum, smul_smul]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => sum_congr rfl fun o _ => ?_
        congr 1
        ring

/-- The quadratic form `∑ p q, G p q x_p x_q`. -/
private noncomputable def quadPoly {k : ℕ} (G : Fin k → Fin k → F) : MvPolynomial (Fin k) F :=
  ∑ p, ∑ q, G p q • (X p * X q)

private theorem quadPoly_add {k : ℕ} (G G' : Fin k → Fin k → F) :
    quadPoly (fun p q => G p q + G' p q) = quadPoly G + quadPoly G' := by
  simp only [quadPoly, add_smul, sum_add_distrib]

private theorem quadPoly_transpose {k : ℕ} (G : Fin k → Fin k → F) :
    quadPoly (fun p q => G q p) = quadPoly G := by
  unfold quadPoly
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [mul_comm]

/-- A quadratic form depends only on the diagonal and on the sums `G p q + G q p`. -/
private theorem quadPoly_eq_upper {k : ℕ} (G : Fin k → Fin k → F) :
    quadPoly G = quadPoly (fun p q => if p < q then G p q + G q p else if p = q then G p q else 0) := by
  have h1 : quadPoly G = quadPoly (fun p q => (if p < q then G p q else 0) +
      (if p = q then G p q else 0)) + quadPoly (fun p q => if q < p then G p q else 0) := by
    rw [← quadPoly_add]
    congr 1
    funext p q
    rcases lt_trichotomy p q with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  rw [h1, ← quadPoly_transpose (fun p q => if q < p then G p q else 0), ← quadPoly_add]
  congr 1
  funext p q
  rcases lt_trichotomy p q with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h.ne', not_lt.mpr h.le]

private theorem linear_mul_linear {k : ℕ} (α β : Fin k → F) :
    (∑ p, α p • X p) * (∑ q, β q • X q) = quadPoly fun p q => α p * β q := by
  rw [sum_mul_sum]
  simp only [quadPoly, smul_mul_smul]

/-- A quadratic algorithm for a bilinear map is one for its coordinate polynomials in any bases. -/
theorem quadraticWithin_of_quadraticAlgorithmWithin {m n k r : ℕ} (bM : Basis (Fin m) F M)
    (bN : Basis (Fin n) F N) (bP : Basis (Fin k) F P) (f : M →ₗ[F] N →ₗ[F] P)
    (h : QuadraticAlgorithmWithin f r) :
    QuadraticWithin (bilinearTensor bM bN bP f).bilinearPolynomial r := by
  classical
  obtain ⟨u, v, c, hc⟩ := h
  have hpol := polar_of_quadraticAlgorithm hc
  let E : Fin (m + n) → M × N := Fin.append (fun i => (bM i, 0)) (fun j => (0, bN j))
  have hlin (g : (M × N) →ₗ[F] F) : (∑ p, g (E p) • X p : MvPolynomial (Fin (m + n)) F).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun p _ => by
      rw [smul_eq_C_mul]
      exact isHomogeneous_C_mul_X _ _
  refine ⟨fun t => ∑ p, u t (E p) • X p, fun t => ∑ p, v t (E p) • X p, fun t => hlin _,
    fun t => hlin _, fun o => ?_⟩
  let GT : Fin (m + n) → Fin (m + n) → F := fun p q => bP.repr (f (E p).1 (E q).2) o
  let GR : Fin (m + n) → Fin (m + n) → F := fun p q =>
    ∑ t, bP.repr (c t) o * (u t (E p) * v t (E q))
  have hT : (bilinearTensor bM bN bP f).bilinearPolynomial o = quadPoly GT := by
    rw [Tensor.bilinearPolynomial_eq_sum]
    simp only [quadPoly, GT, Fin.sum_univ_add, E, Fin.append_left, Fin.append_right, map_zero,
      LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply, zero_smul, sum_const_zero, zero_add,
      add_zero, bilinearTensor, smul_mul_assoc]
  have hR : (∑ t, bP.repr (c t) o • ((∑ p, u t (E p) • X p) * (∑ p, v t (E p) • X p)) :
      MvPolynomial (Fin (m + n)) F) = quadPoly GR := by
    simp only [linear_mul_linear, quadPoly, smul_sum, smul_smul, GR, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
  have hGT (p q : Fin (m + n)) : GT p q + GT q p = GR p q + GR q p := by
    simp only [GT, GR, ← map_add, ← Finsupp.add_apply, hpol (E p) (E q), map_sum, map_smul,
      Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  have hGd (p : Fin (m + n)) : GT p p = GR p p := by
    simp only [GT, GR, hc, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun t _ => by ring
  have key : (bilinearTensor bM bN bP f).bilinearPolynomial o =
      ∑ t, bP.repr (c t) o • ((∑ p, u t (E p) • X p) * (∑ p, v t (E p) • X p)) := by
    rw [hT, hR, quadPoly_eq_upper GT, quadPoly_eq_upper GR]
    congr 1
    funext p q
    split_ifs with h1 h2
    · exact hGT p q
    · subst h2; exact hGd p
    · rfl
  rw [key]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

variable [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]

/-- A quadratic algorithm for a bilinear map bounds the number of products of quadratic algorithms
for its coordinate polynomials. -/
theorem quadraticComplexity_bilinearPolynomials_le_of_quadraticAlgorithmWithin
    (f : M →ₗ[F] N →ₗ[F] P) {r : ℕ} (h : QuadraticAlgorithmWithin f r) :
    quadraticComplexity (bilinearPolynomials f) ≤ r :=
  quadraticComplexity_le (quadraticWithin_of_quadraticAlgorithmWithin _ _ _ f h)

/-- A quadratic algorithm for a bilinear map bounds the number of products of straight-line
programs for its coordinate polynomials. -/
theorem multiplicativeComplexity_bilinearPolynomials_le_of_quadraticAlgorithmWithin
    (f : M →ₗ[F] N →ₗ[F] P) {r : ℕ} (h : QuadraticAlgorithmWithin f r) :
    multiplicativeComplexity (bilinearPolynomials f) ≤ r := by
  rw [multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity]
  exact quadraticComplexity_bilinearPolynomials_le_of_quadraticAlgorithmWithin f h

/-- A quadratic algorithm for the coordinate polynomials of a bilinear map is one for the map. -/
theorem quadraticAlgorithmWithin_of_bilinearPolynomials (f : M →ₗ[F] N →ₗ[F] P) {r : ℕ}
    (h : QuadraticWithin (bilinearPolynomials f) r) : QuadraticAlgorithmWithin f r :=
  quadraticAlgorithmWithin_of_quadraticWithin _ _ _ f h

/-- A lower bound on every quadratic algorithm for `f` bounds the number of products of quadratic
algorithms for its coordinate polynomials. -/
theorem le_quadraticComplexity_of_forall (f : M →ₗ[F] N →ₗ[F] P) {b : ℕ}
    (h : ∀ r, QuadraticAlgorithmWithin f r → b ≤ r) :
    b ≤ quadraticComplexity (bilinearPolynomials f) :=
  h _ (quadraticAlgorithmWithin_of_bilinearPolynomials f
    (Nat.sInf_mem (exists_quadraticWithin_bilinearPolynomials f)))

/-- A lower bound on every quadratic algorithm for `f` bounds the number of products of
straight-line programs for its coordinate polynomials. -/
theorem le_multiplicativeComplexity_of_forall (f : M →ₗ[F] N →ₗ[F] P) {b : ℕ}
    (h : ∀ r, QuadraticAlgorithmWithin f r → b ≤ r) :
    b ≤ multiplicativeComplexity (bilinearPolynomials f) := by
  rw [multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity]
  exact le_quadraticComplexity_of_forall f h

end Forms

/-! ### Killing products on subspaces -/

section Kill

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- Cutting a subspace by the kernel of a linear form that does not vanish on it lowers its
dimension by one. -/
theorem finrank_inf_ker_add_one [FiniteDimensional F V] (W : Submodule F V) (w : V →ₗ[F] F)
    {z : V} (hz : z ∈ W) (hwz : w z ≠ 0) :
    finrank F ↥(W ⊓ LinearMap.ker w) + 1 = finrank F W := by
  have hz0 : z ≠ 0 := fun h => hwz (by rw [h, map_zero])
  have hsup : (W ⊓ LinearMap.ker w) ⊔ (F ∙ z) = W := by
    apply le_antisymm
    · exact sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
    · intro l hl
      rw [← sub_add_cancel l ((w l / w z) • z)]
      refine Submodule.add_mem_sup (Submodule.mem_inf.mpr ⟨W.sub_mem hl (W.smul_mem _ hz), ?_⟩)
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z))
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hwz, sub_self]
  have hinf : (W ⊓ LinearMap.ker w) ⊓ (F ∙ z) = ⊥ := by
    rw [eq_bot_iff]
    intro l hl
    obtain ⟨hl₁, hlz⟩ := Submodule.mem_inf.mp hl
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hlz
    have hk := (Submodule.mem_inf.mp hl₁).2
    rw [LinearMap.mem_ker, map_smul, smul_eq_mul] at hk
    rw [(mul_eq_zero.mp hk).resolve_right hwz, zero_smul]
    exact Submodule.zero_mem _
  have h := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ LinearMap.ker w) (F ∙ z)
  rw [hsup, hinf, finrank_bot, finrank_span_singleton hz0] at h
  omega

/-- Killing products one at a time. Starting from `L₀`, there is a subspace `L ≤ L₀` and a set
`K` of products from `pool` such that every product in `K` has a factor that vanishes on `L`,
`L` has codimension `K.card` in `L₀`, `L` together with `L₀ ∩ J` spans `L₀`, and every other
product of `pool` has both factors vanishing on `L ∩ J`. -/
theorem exists_kill [FiniteDimensional F V] {ι : Type*} [DecidableEq ι]
    (u v : ι → V →ₗ[F] F) (pool : Finset ι) (J L₀ : Submodule F V) :
    ∃ (L : Submodule F V) (K : Finset ι), L ≤ L₀ ∧ K ⊆ pool ∧
      (∀ t ∈ K, (∀ z ∈ L, u t z = 0) ∨ (∀ z ∈ L, v t z = 0)) ∧
      L ⊔ (L₀ ⊓ J) = L₀ ∧ finrank F L + K.card = finrank F L₀ ∧
      ∀ t ∈ pool, t ∉ K → ∀ z ∈ L ⊓ J, u t z = 0 ∧ v t z = 0 := by
  suffices H : ∀ (m : ℕ) (L : Submodule F V) (K : Finset ι), pool.card - K.card = m → L ≤ L₀ →
      K ⊆ pool → (∀ t ∈ K, (∀ z ∈ L, u t z = 0) ∨ (∀ z ∈ L, v t z = 0)) →
      L ⊔ (L₀ ⊓ J) = L₀ → finrank F L + K.card = finrank F L₀ →
      ∃ (L' : Submodule F V) (K' : Finset ι), L' ≤ L₀ ∧ K' ⊆ pool ∧
        (∀ t ∈ K', (∀ z ∈ L', u t z = 0) ∨ (∀ z ∈ L', v t z = 0)) ∧
        L' ⊔ (L₀ ⊓ J) = L₀ ∧ finrank F L' + K'.card = finrank F L₀ ∧
        ∀ t ∈ pool, t ∉ K' → ∀ z ∈ L' ⊓ J, u t z = 0 ∧ v t z = 0 from
    H _ L₀ ∅ rfl le_rfl (empty_subset _) (by simp) (sup_eq_left.mpr inf_le_left) (by simp)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro L K hm hL hK hkill hsup hdim
    by_cases hstuck : ∀ t ∈ pool, t ∉ K → ∀ z ∈ L ⊓ J, u t z = 0 ∧ v t z = 0
    · exact ⟨L, K, hL, hK, hkill, hsup, hdim, hstuck⟩
    push Not at hstuck
    obtain ⟨t, htp, htK, z, hz, hne⟩ := hstuck
    obtain ⟨w, hw, hwz⟩ : ∃ w : V →ₗ[F] F, (w = u t ∨ w = v t) ∧ w z ≠ 0 := by
      by_cases h0 : u t z = 0
      · exact ⟨v t, Or.inr rfl, hne h0⟩
      · exact ⟨u t, Or.inl rfl, h0⟩
    have hzL := (Submodule.mem_inf.mp hz).1
    have hzJ := (Submodule.mem_inf.mp hz).2
    have hsub : insert t K ⊆ pool := insert_subset htp hK
    have hlt : K.card < pool.card := by
      have := card_le_card hsub
      rw [card_insert_of_notMem htK] at this
      omega
    refine ih (pool.card - (insert t K).card) ?_ (L ⊓ LinearMap.ker w) (insert t K) rfl
      (inf_le_left.trans hL) hsub ?_ ?_ ?_
    · rw [card_insert_of_notMem htK]
      omega
    · intro t' ht'
      rcases mem_insert.mp ht' with rfl | ht'
      · rcases hw with rfl | rfl
        · exact Or.inl fun y hy => (Submodule.mem_inf.mp hy).2
        · exact Or.inr fun y hy => (Submodule.mem_inf.mp hy).2
      · rcases hkill t' ht' with h | h
        · exact Or.inl fun y hy => h y (Submodule.mem_inf.mp hy).1
        · exact Or.inr fun y hy => h y (Submodule.mem_inf.mp hy).1
    · apply le_antisymm
      · exact sup_le (inf_le_left.trans hL) inf_le_left
      · calc L₀ = L ⊔ (L₀ ⊓ J) := hsup.symm
          _ ≤ (L ⊓ LinearMap.ker w) ⊔ (L₀ ⊓ J) := by
            refine sup_le ?_ le_sup_right
            intro l hl
            rw [← sub_add_cancel l ((w l / w z) • z)]
            refine Submodule.add_mem_sup
              (Submodule.mem_inf.mpr ⟨L.sub_mem hl (L.smul_mem _ hzL), ?_⟩)
              ((L₀ ⊓ J).smul_mem _ (Submodule.mem_inf.mpr ⟨hL hzL, hzJ⟩))
            rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hwz,
              sub_self]
    · have h1 := finrank_inf_ker_add_one L w hzL hwz
      rw [card_insert_of_notMem htK]
      omega

/-- When `L + J` is everything, some linear map sends each point into `L` and differs from it by
an element of `J`. -/
theorem exists_retraction_of_sup_eq_top (L J : Submodule F V) (h : L ⊔ J = ⊤) :
    ∃ σ : V →ₗ[F] V, ∀ z, σ z ∈ L ∧ z - σ z ∈ J := by
  let g : L →ₗ[F] V ⧸ J := J.mkQ.comp L.subtype
  have hg : LinearMap.range g = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨z, rfl⟩ := J.mkQ_surjective q
    have hz : z ∈ L ⊔ J := by rw [h]; exact Submodule.mem_top
    obtain ⟨l, hl, j, hj, rfl⟩ := Submodule.mem_sup.mp hz
    refine ⟨⟨l, hl⟩, ?_⟩
    change J.mkQ l = J.mkQ (l + j)
    have hj0 : J.mkQ j = 0 := (Submodule.Quotient.mk_eq_zero J).mpr hj
    rw [map_add, hj0, add_zero]
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective hg
  refine ⟨L.subtype.comp (s.comp J.mkQ), fun z => ⟨(s (J.mkQ z)).2, ?_⟩⟩
  have he := LinearMap.congr_fun hs (J.mkQ z)
  change Submodule.Quotient.mk (s (J.mkQ z) : V) = Submodule.Quotient.mk z at he
  exact (Submodule.Quotient.eq J).mp he.symm

end Kill

/-! ### Algebras -/

section Algebra

variable {F : Type*} [Field F]

/-- Isomorphic algebras have quadratic algorithms with the same number of products. -/
theorem QuadraticAlgorithmWithin.congr_mul {A A' : Type*} [Ring A] [Algebra F A] [Ring A']
    [Algebra F A'] (e : A ≃ₐ[F] A') {r : ℕ} (h : QuadraticAlgorithmWithin (LinearMap.mul F A) r) :
    QuadraticAlgorithmWithin (LinearMap.mul F A') r := by
  obtain ⟨u, v, c, hc⟩ := h
  have h' := QuadraticAlgorithmWithin.of_kill hc (f' := LinearMap.mul F A')
    (LinearMap.prodMap e.symm.toLinearMap e.symm.toLinearMap) e.toLinearMap
    (fun x y => by simp [map_mul]) ∅ (by simp)
  simpa using h'

variable {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]

/-- Passing to the quotient by a nilpotent two-sided ideal `I` removes `2 dim I` products of a
quadratic algorithm for the multiplication. -/
theorem QuadraticAlgorithmWithin.quotient_of_isNilpotent (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I) {r : ℕ} (h : QuadraticAlgorithmWithin (LinearMap.mul F A) r) :
    ∃ r', QuadraticAlgorithmWithin (LinearMap.mul F (A ⧸ I)) r' ∧
      r' + 2 * finrank F (I.restrictScalars F) ≤ r := by
  classical
  obtain ⟨u, v, c, hc⟩ := h
  have hpol := polar_of_quadraticAlgorithm hc
  let I' := I.restrictScalars F
  let J : Submodule F (A × A) := I'.prod I'
  obtain ⟨L, K, -, -, hkill, hsup, hdim, hstuck⟩ := exists_kill u v univ J ⊤
  rw [top_inf_eq] at hsup
  have hzero (z : A × A) (hz : z ∈ L ⊓ J) (z' : A × A) (hz' : z' ∈ L) :
      z.1 * z'.2 + z'.1 * z.2 = 0 := by
    have he := hpol z z'
    simp only [LinearMap.mul_apply'] at he
    rw [he]
    refine sum_eq_zero fun t _ => ?_
    by_cases htK : t ∈ K
    · rcases hkill t htK with h0 | h0
      · rw [h0 z (Submodule.mem_inf.mp hz).1, h0 z' hz', zero_mul, zero_mul, add_zero, zero_smul]
      · rw [h0 z (Submodule.mem_inf.mp hz).1, h0 z' hz', mul_zero, mul_zero, add_zero,
          zero_smul]
    · obtain ⟨h1, h2⟩ := hstuck t (mem_univ t) htK z hz
      rw [h1, h2, zero_mul, mul_zero, add_zero, zero_smul]
  have hbot : L ⊓ J = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp (Submodule.mem_inf.mp hz).2
    have hx' : z.1 ∈ I := hx
    have hy' : z.2 ∈ I := hy
    have hmem (p : A × A) : p ∈ L ⊔ J := by rw [hsup]; exact Submodule.mem_top
    obtain ⟨l₁, hl₁, j₁, hj₁, h₁⟩ := Submodule.mem_sup.mp (hmem ((0 : A), (1 : A)))
    obtain ⟨l₂, hl₂, j₂, hj₂, h₂⟩ := Submodule.mem_sup.mp (hmem ((1 : A), (0 : A)))
    obtain ⟨ha, hb⟩ := Submodule.mem_prod.mp hj₁
    obtain ⟨hc', hd⟩ := Submodule.mem_prod.mp hj₂
    have ha' : j₁.1 ∈ I := ha
    have hb' : j₁.2 ∈ I := hb
    have hc'' : j₂.1 ∈ I := hc'
    have hd' : j₂.2 ∈ I := hd
    have e₁ := hzero z hz l₁ hl₁
    have e₂ := hzero z hz l₂ hl₂
    rw [eq_sub_of_add_eq h₁] at e₁
    rw [eq_sub_of_add_eq h₂] at e₂
    simp only [Prod.fst_sub, Prod.snd_sub] at e₁ e₂
    have hx₁ : z.1 = z.1 * j₁.2 + j₁.1 * z.2 := eq_of_sub_eq_zero (by rw [← e₁]; noncomm_ring)
    have hy₁ : z.2 = j₂.1 * z.2 + z.1 * j₂.2 := eq_of_sub_eq_zero (by rw [← e₂]; noncomm_ring)
    have hpow (k : ℕ) : z.1 ∈ I ^ k ∧ z.2 ∈ I ^ k := by
      induction k with
      | zero =>
        simp only [Submodule.pow_zero, Ideal.one_eq_top, Submodule.mem_top, and_self]
      | succ k ih =>
        constructor
        · rw [hx₁]
          refine Ideal.add_mem _ ?_ ?_
          · rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul ih.1 hb'
          · rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul ha' ih.2
        · rw [hy₁]
          refine Ideal.add_mem _ ?_ ?_
          · rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hc'' ih.2
          · rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul ih.1 hd'
    obtain ⟨e, he⟩ := hI
    obtain ⟨h1, h2⟩ := hpow e
    rw [he] at h1 h2
    exact Prod.ext (Ideal.mem_bot.mp h1) (Ideal.mem_bot.mp h2)
  have hJ : finrank F J = 2 * finrank F I' := by
    rw [(Submodule.prodEquiv I' I').finrank_eq, Module.finrank_prod]
    ring
  have hcard : K.card = 2 * finrank F I' := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L J
    rw [hsup, hbot, finrank_bot, finrank_top] at h
    rw [finrank_top] at hdim
    omega
  obtain ⟨σ', hσ'⟩ := exists_retraction_of_sup_eq_top L J hsup
  let q := Ideal.Quotient.mkₐ F I
  obtain ⟨sec, hsec⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective F I))
  have hsec' (x : A ⧸ I) : q (sec x) = x := LinearMap.congr_fun hsec x
  let σ := σ'.comp (sec.prodMap sec)
  have hq (a b : A) (hab : a - b ∈ I) : q b = q a := by
    rw [Ideal.Quotient.mkₐ_eq_mk]
    exact (Ideal.Quotient.eq.mpr hab).symm
  refine ⟨r - K.card, QuadraticAlgorithmWithin.of_kill hc σ q.toLinearMap (fun x y => ?_) K
    (fun t ht => ?_), ?_⟩
  · obtain ⟨-, hJm⟩ := hσ' (sec x, sec y)
    obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp hJm
    have h1' : q (σ (x, y)).1 = x := by
      change q (σ' (sec x, sec y)).1 = x
      rw [hq (sec x) (σ' (sec x, sec y)).1 h1, hsec']
    have h2' : q (σ (x, y)).2 = y := by
      change q (σ' (sec x, sec y)).2 = y
      rw [hq (sec y) (σ' (sec x, sec y)).2 h2, hsec']
    simp only [LinearMap.mul_apply', AlgHom.toLinearMap_apply, map_mul, h1', h2']
  · rcases hkill t ht with h0 | h0
    · exact Or.inl fun z => h0 _ (hσ' _).1
    · exact Or.inr (Or.inl fun z => h0 _ (hσ' _).1)
  · have h1 := card_le_univ K
    rw [Fintype.card_fin] at h1
    change r - K.card + 2 * finrank F I' ≤ r
    omega

end Algebra

/-! ### A simple factor -/

section Matrix

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D] {d : ℕ}


/-- The first row of a matrix. -/
private def topRow : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) →ₗ[F] (Fin (d + 1) → D) where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem topRow_surjective : Function.Surjective (topRow : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) →ₗ[F] _) := by
  intro v
  refine ⟨fun i => if i = 0 then v else 0, ?_⟩
  change (if (0 : Fin (d + 1)) = 0 then v else 0) = v
  exact ite_eq_left rfl

private theorem topRow_mul_zero (x y : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (hx : topRow (F := F) x = 0) :
    topRow (F := F) (x * y) = 0 := by
  funext j
  change ∑ k, x 0 k * y k j = 0
  exact sum_eq_zero fun k _ => by rw [show x 0 k = 0 from congrFun hx k, zero_mul]

private theorem eq_zero_of_mul_eq_zero_on_topRow_ker (h : d ≠ 0) (y : (Matrix (Fin (d + 1)) (Fin (d + 1)) D))
    (hy : ∀ x : (Matrix (Fin (d + 1)) (Fin (d + 1)) D), topRow (F := F) x = 0 → x * y = 0) : y = 0 := by
  let i : Fin (d + 1) := ⟨1, by omega⟩
  have hi : i ≠ 0 := by intro he; have := congrArg Fin.val he; simp [i] at this
  ext j k
  have hz := hy (Matrix.single i j 1) (by
    funext l
    change Matrix.single i j (1 : D) 0 l = 0
    simp [Matrix.single, hi])
  have he := congrFun (congrFun hz i) k
  simpa only [Matrix.single_mul_apply_same, one_mul, Matrix.zero_apply] using he

private theorem topRow_condition_eq_zero_of_size_one (W : Submodule F (Fin 1 → D))
    (hW : W ≠ ⊤) (y : Matrix (Fin 1) (Fin 1) D)
    (hy : ∀ x, topRow (F := F) (d := 0) (x * y) ∈ W) : y = 0 := by
  by_contra hy0
  have hy00 : y 0 0 ≠ 0 := by
    intro h
    apply hy0
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact h
  let z : Matrix (Fin 1) (Fin 1) D := Matrix.single 0 0 (y 0 0)⁻¹
  have hz : z * y = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [z, inv_mul_cancel₀ hy00]
  apply hW (eq_top_iff.mpr ?_)
  intro a _
  obtain ⟨x, rfl⟩ := topRow_surjective (F := F) (D := D) (d := 0) a
  simpa only [mul_assoc, hz, mul_one] using hy (x * z)

private theorem topRow_condition_eq_zero_of_dimension_one (hd : d = 0)
    (W : Submodule F (Fin (d + 1) → D)) (hW : W ≠ ⊤) (y : (Matrix (Fin (d + 1)) (Fin (d + 1)) D))
    (hy : ∀ x, topRow (F := F) (x * y) ∈ W) : y = 0 := by
  subst d
  exact topRow_condition_eq_zero_of_size_one W hW y hy

/-- If the first rows of all products `x * v * y` lie in a proper subspace, then `v = 0`. -/
private theorem eq_zero_of_topRow_mul_mul_mem (W : Submodule F (Fin (d + 1) → D)) (hW : W ≠ ⊤)
    (v : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (h : ∀ x y : (Matrix (Fin (d + 1)) (Fin (d + 1)) D), topRow (F := F) (x * v * y) ∈ W) : v = 0 := by
  by_contra hv
  obtain ⟨i, j, hij⟩ : ∃ i j, v i j ≠ 0 := by
    by_contra! hh
    exact hv (by ext i j; exact hh i j)
  apply hW (eq_top_iff.mpr ?_)
  intro a _
  let x : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) := Matrix.single 0 i 1
  let y : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) := Matrix.of fun k l => if k = j then (v i j)⁻¹ * a l else 0
  have he : topRow (F := F) (x * v * y) = a := by
    funext l
    change (x * v * y) 0 l = a l
    rw [Matrix.mul_apply, sum_eq_single j]
    · rw [Matrix.single_mul_apply_same, one_mul]
      simp only [y, Matrix.of_apply, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ hij, one_mul]
    · intro k _ hk
      simp [y, hk]
    · simp
  rw [← he]
  exact h x y

variable [Module.Finite F D] (d) (B : Type*) [Ring B] [Algebra F B] [Module.Finite F B]

/-- A matrix factor `(Matrix (Fin (d + 1)) (Fin (d + 1)) D)` of `(Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B` removes `2 dim (Matrix (Fin (d + 1)) (Fin (d + 1)) D) - 1` products of a quadratic algorithm
for the multiplication. -/
private theorem matrix_factor_quadratic {r : ℕ}
    (h : QuadraticAlgorithmWithin (LinearMap.mul F ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) r) :
    ∃ r', QuadraticAlgorithmWithin (LinearMap.mul F B) r' ∧ r' + (2 * finrank F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) - 1) ≤ r := by
  classical
  obtain ⟨u, v, c, hc⟩ := h
  have hpol := polar_of_quadraticAlgorithm hc
  let U := Fin (d + 1) → D
  let ρ : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) →ₗ[F] U := topRow
  have hS (z z' : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) :
      (z.1 * z'.2 + z'.1 * z.2).1 = ∑ t, (u t z * v t z' + u t z' * v t z) • (c t).1 := by
    have he := hpol z z'
    simp only [LinearMap.mul_apply'] at he
    rw [he, Prod.fst_sum]
    simp only [Prod.smul_fst]
  let vv : Fin r → U := fun t => ρ (c t).1
  have hv : Submodule.span F (vv '' (↑(univ : Finset (Fin r)) : Set (Fin r))) = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨x, rfl⟩ := topRow_surjective (F := F) (D := D) (d := d) z
    have hx := hS ((x, 0), (0, 0)) ((0, 0), (1, 0))
    change x * 1 + 0 * 0 = _ at hx
    rw [mul_one, mul_zero, add_zero] at hx
    change ρ x ∈ _
    rw [hx, map_sum]
    simp only [map_smul]
    exact Submodule.sum_mem _ fun t ht =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)
  obtain ⟨s, _, es, hes⟩ := exists_basis_in univ vv hv
  have hsc : s.card = finrank F U := by
    simpa only [Fintype.card_coe] using (Module.finrank_eq_card_basis es).symm
  obtain ⟨w, hws, hwc⟩ := exists_subset_card_eq (s := s) (n := finrank F U - 1)
    (by rw [hsc]; omega)
  have hwlin : LinearIndependent F (fun i : w => vv i) := by
    let ι (i : w) : s := ⟨i, hws i.2⟩
    have hi : Function.Injective ι :=
      fun _ _ hh => Subtype.ext (congrArg (fun i : s => (i : Fin r)) hh)
    have he : ⇑es ∘ ι = fun i : w => vv i := funext fun i => hes (ι i)
    rw [← he]
    exact es.linearIndependent.comp ι hi
  let W := Submodule.span F (Set.range fun i : w => vv i)
  let bW := Basis.span hwlin
  have hW : W ≠ ⊤ := by
    have hcard : finrank F W = w.card := by
      simpa only [Fintype.card_coe] using Module.finrank_eq_card_basis bW
    have hpos : 0 < finrank F U := Module.finrank_pos
    intro htop
    rw [htop, finrank_top, hwc] at hcard
    omega
  let Cw := Submodule.span F ((fun t => (c t).1) '' (w : Set (Fin r)))
  have hmemw (z z' : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B))
      (h0 : ∀ t, t ∉ w → u t z * v t z' + u t z' * v t z = 0) :
      (z.1 * z'.2 + z'.1 * z.2).1 ∈ Cw := by
    rw [hS]
    exact sum_smul_mem_span_of_zero w (fun t => (c t).1) _ h0
  have hρW (e : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (he : e ∈ Cw) : ρ e ∈ W := by
    have hm := Submodule.mem_map_of_mem (f := ρ) he
    rw [Submodule.map_span, ← Set.image_comp] at hm
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  have hzeroW (e : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (he : e ∈ Cw) (hρ : ρ e = 0) : e = 0 := by
    have he' : e ∈ Submodule.span F (Set.range fun i : w => (c i).1) := by
      have hwr : (fun t => (c t).1) '' (w : Set (Fin r)) = Set.range fun i : w => (c i).1 := by
        ext
        aesop
      rw [← hwr]
      exact he
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp he'
    have hz : ∑ i, k i • vv i = 0 := by
      rw [← hρ, ← hk, map_sum]
      simp only [map_smul, vv]
    have hk0 := Fintype.linearIndependent_iff.mp hwlin k hz
    rw [← hk]
    exact sum_eq_zero fun i _ => by rw [hk0 i, zero_smul]
  let Λ : Submodule F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) :=
    { carrier := {y | ∀ x : (Matrix (Fin (d + 1)) (Fin (d + 1)) D), ρ (x * y) ∈ W}
      add_mem' := fun ha hb x => by rw [mul_add, map_add]; exact W.add_mem (ha x) (hb x)
      zero_mem' := fun x => by rw [mul_zero, map_zero]; exact W.zero_mem
      smul_mem' := fun a y hy x => by
        rw [mul_smul_comm, map_smul]
        exact W.smul_mem a (hy x) }
  have hΛmul (x y : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (hy : y ∈ Λ) : x * y ∈ Λ := fun x' => by
    rw [← mul_assoc]
    exact hy (x' * x)
  have hΛ (a : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (h : ∀ y, a * y ∈ Λ) : a = 0 :=
    eq_zero_of_topRow_mul_mul_mem W hW a fun x y => by rw [mul_assoc]; exact h y x
  have hΛV (g : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (hg : g ∈ Λ) (h : ∀ a : (Matrix (Fin (d + 1)) (Fin (d + 1)) D), ρ a = 0 → a * g = 0) : g = 0 := by
    by_cases hd : d = 0
    · exact topRow_condition_eq_zero_of_dimension_one hd W hW g hg
    · exact eq_zero_of_mul_eq_zero_on_topRow_ker hd g h
  let Φ : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) × (Matrix (Fin (d + 1)) (Fin (d + 1)) D) →ₗ[F] ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) :=
    LinearMap.prodMap (LinearMap.inl F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) B) (LinearMap.inl F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) B)
  have hΦinj : Function.Injective Φ := by
    intro p p' hp
    have h1 := congrArg (fun z : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) => z.1.1) hp
    have h2 := congrArg (fun z : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) => z.2.1) hp
    exact Prod.ext h1 h2
  let Vρ := LinearMap.ker ρ
  have memJ (p q : Submodule F (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (z : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) :
      z ∈ (p.prod q).map Φ ↔ ∃ a ∈ p, ∃ b ∈ q, z = ((a, 0), (b, 0)) := by
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨a, (Submodule.mem_prod.mp hab).1, b, (Submodule.mem_prod.mp hab).2, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨(a, b), Submodule.mem_prod.mpr ⟨ha, hb⟩, rfl⟩
  let JT := ((⊥ : Submodule F (Matrix (Fin (d + 1)) (Fin (d + 1)) D)).prod Λ).map Φ
  let JA := (Vρ.prod Λ).map Φ
  let JE := (Vρ.prod ⊤).map Φ
  have hTA : JT ≤ JA := Submodule.map_mono (Submodule.prod_mono bot_le le_rfl)
  have hAE : JA ≤ JE := Submodule.map_mono (Submodule.prod_mono le_rfl le_top)
  have hkillterm (Ks : Finset (Fin r)) (Ls : Submodule F (((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)))
      (hk : ∀ t ∈ Ks, (∀ y ∈ Ls, u t y = 0) ∨ (∀ y ∈ Ls, v t y = 0))
      (z z' : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) (hz : z ∈ Ls) (hz' : z' ∈ Ls) (t : Fin r) (ht : t ∈ Ks) :
      u t z * v t z' + u t z' * v t z = 0 := by
    rcases hk t ht with h0 | h0
    · rw [h0 z hz, h0 z' hz', zero_mul, zero_mul, add_zero]
    · rw [h0 z hz, h0 z' hz', mul_zero, mul_zero, add_zero]
  have hstuckterm (t : Fin r) (z z' : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) (h : u t z = 0 ∧ v t z = 0) :
      u t z * v t z' + u t z' * v t z = 0 := by
    rw [h.1, h.2, zero_mul, mul_zero, add_zero]
  -- first stage: the left ideal `Λ` in the second input
  obtain ⟨LT, KT, -, hKT, killT, supT, dimT, stuckT⟩ := exists_kill u v wᶜ JT ⊤
  rw [top_inf_eq] at supT
  have botT : LT ⊓ JT = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    obtain ⟨hzL, hzJ⟩ := Submodule.mem_inf.mp hz
    obtain ⟨a, ha, g, hg, rfl⟩ := (memJ ⊥ Λ z).mp hzJ
    rw [Submodule.mem_bot] at ha
    subst ha
    suffices hg0 : g = 0 by rw [hg0]; rfl
    refine hΛV g hg fun a' ha' => ?_
    have hm : (((a', 0), (0, 0)) : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) ∈ LT ⊔ JT := by
      rw [supT]; exact Submodule.mem_top
    obtain ⟨l, hl, j, hj, hlj⟩ := Submodule.mem_sup.mp hm
    obtain ⟨a'', ha'', g'', -, rfl⟩ := (memJ ⊥ Λ j).mp hj
    rw [Submodule.mem_bot] at ha''
    subst ha''
    have hl' : l = ((a', 0), (-g'', 0)) := by
      rw [eq_sub_of_add_eq hlj]
      simp only [Prod.mk_sub_mk, sub_zero, zero_sub]
    have hmem := hmemw ((0, 0), (g, 0)) l fun t ht => by
      by_cases htK : t ∈ KT
      · exact hkillterm KT LT killT _ _ hzL hl t htK
      · exact hstuckterm t _ _ (stuckT t (mem_compl.mpr ht) htK _ hz)
    rw [hl'] at hmem
    change 0 * -g'' + a' * g ∈ Cw at hmem
    rw [zero_mul, zero_add] at hmem
    exact hzeroW _ hmem (topRow_mul_zero a' g ha')
  -- second stage: the first input in `Vρ`
  obtain ⟨LA, KA, hLA, hKA, killA, supA, dimA, stuckA⟩ := exists_kill u v (w ∪ KT)ᶜ JA LT
  have botA : LA ⊓ JA = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    obtain ⟨hzL, hzJ⟩ := Submodule.mem_inf.mp hz
    have hzLT := hLA hzL
    obtain ⟨a, ha, g, hg, rfl⟩ := (memJ Vρ Λ z).mp hzJ
    have ha0 : a = 0 := by
      refine hΛ a fun y => ?_
      have hm : (((0, 0), (y, 0)) : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) ∈ LT ⊔ JT := by
        rw [supT]; exact Submodule.mem_top
      obtain ⟨lT, hlT, jT, hjT, h1⟩ := Submodule.mem_sup.mp hm
      have hlT' : lT ∈ LA ⊔ (LT ⊓ JA) := by rw [supA]; exact hlT
      obtain ⟨lA, hlA, m, hm', h2⟩ := Submodule.mem_sup.mp hlT'
      have hsum : m + jT ∈ JA := JA.add_mem (Submodule.mem_inf.mp hm').2 (hTA hjT)
      obtain ⟨a'', ha'', g'', hg'', hag⟩ := (memJ Vρ Λ _).mp hsum
      have hlA' : lA = ((-a'', 0), (y - g'', 0)) := by
        have he : lA = ((0, 0), (y, 0)) - (m + jT) := by
          rw [← h1, ← h2]
          abel
        rw [he, hag]
        simp only [Prod.mk_sub_mk, zero_sub, sub_zero]
      have hmem := hmemw ((a, 0), (g, 0)) lA fun t ht => by
        by_cases htT : t ∈ KT
        · exact hkillterm KT LT killT _ _ hzLT (hLA hlA) t htT
        · by_cases htA : t ∈ KA
          · exact hkillterm KA LA killA _ _ hzL hlA t htA
          · exact hstuckterm t _ _ (stuckA t (mem_compl.mpr fun h =>
              (mem_union.mp h).elim ht htT) htA _ hz)
      rw [hlA'] at hmem
      change a * (y - g'') + -a'' * g ∈ Cw at hmem
      have hρa : ρ a = 0 := LinearMap.mem_ker.mp ha
      have hρa'' : ρ (-a'') = 0 := by rw [map_neg, LinearMap.mem_ker.mp ha'', neg_zero]
      have he0 := hzeroW _ hmem (by
        rw [map_add, topRow_mul_zero _ _ hρa, topRow_mul_zero _ _ hρa'', add_zero])
      have hy1 : a * (y - g'') = a'' * g := by
        rw [← sub_eq_zero, ← he0]
        noncomm_ring
      have hy2 : a * y = a * (y - g'') + a * g'' := by noncomm_ring
      rw [hy2, hy1]
      exact Λ.add_mem (hΛmul a'' g hg) (hΛmul a g'' hg'')
    subst ha0
    have hz' : (((0 : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)), (0 : B)), ((g, 0) : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) ∈ LT ⊓ JT :=
      Submodule.mem_inf.mpr ⟨hzLT, (memJ ⊥ Λ _).mpr ⟨0, Submodule.zero_mem _, g, hg, rfl⟩⟩
    rw [botT, Submodule.mem_bot] at hz'
    exact hz'
  -- third stage: everything else of the two matrix inputs
  obtain ⟨LB, KB, hLB, hKB, killB, supB, dimB, stuckB⟩ :=
    exists_kill u v (w ∪ KT ∪ KA)ᶜ JE LA
  have supE : LB ⊔ JE = ⊤ := by
    apply eq_top_iff.mpr
    calc (⊤ : Submodule F (((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B))) = LT ⊔ JT := supT.symm
      _ ≤ LB ⊔ JE := by
        refine sup_le ?_ ((hTA.trans hAE).trans le_sup_right)
        rw [← supA]
        refine sup_le ?_ (inf_le_right.trans (hAE.trans le_sup_right))
        rw [← supB]
        exact sup_le le_sup_left (inf_le_right.trans le_sup_right)
  have botB : LB ⊓ JE = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    obtain ⟨hzL, hzJ⟩ := Submodule.mem_inf.mp hz
    have hzLA := hLB hzL
    have hzLT := hLA hzLA
    obtain ⟨a, ha, g, -, rfl⟩ := (memJ Vρ ⊤ z).mp hzJ
    have hg : g ∈ Λ := by
      intro x
      have hm : (((x, 0), (0, 0)) : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) ∈ LB ⊔ JE := by
        rw [supE]; exact Submodule.mem_top
      obtain ⟨l, hl, j, hj, hlj⟩ := Submodule.mem_sup.mp hm
      obtain ⟨aj, haj, sj, -, rfl⟩ := (memJ Vρ ⊤ j).mp hj
      have hl' : l = ((x - aj, 0), (-sj, 0)) := by
        rw [eq_sub_of_add_eq hlj]
        simp only [Prod.mk_sub_mk, sub_zero, zero_sub]
      have hmem := hmemw ((a, 0), (g, 0)) l fun t ht => by
        by_cases htT : t ∈ KT
        · exact hkillterm KT LT killT _ _ hzLT (hLA (hLB hl)) t htT
        · by_cases htA : t ∈ KA
          · exact hkillterm KA LA killA _ _ hzLA (hLB hl) t htA
          · by_cases htB : t ∈ KB
            · exact hkillterm KB LB killB _ _ hzL hl t htB
            · exact hstuckterm t _ _ (stuckB t (mem_compl.mpr fun h =>
                (mem_union.mp h).elim (fun h' => (mem_union.mp h').elim ht htT) htA) htB _ hz)
      rw [hl'] at hmem
      change a * -sj + (x - aj) * g ∈ Cw at hmem
      have h1 := hρW _ hmem
      have h2 : ρ (a * -sj + (x - aj) * g) = ρ (x * g) := by
        rw [map_add, topRow_mul_zero _ _ (LinearMap.mem_ker.mp ha), zero_add, sub_mul, map_sub,
          topRow_mul_zero _ _ (LinearMap.mem_ker.mp haj), sub_zero]
      rw [h2] at h1
      exact h1
    have hz' : (((a, 0), (g, 0)) : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) ∈ LA ⊓ JA :=
      Submodule.mem_inf.mpr ⟨hzLA, (memJ Vρ Λ _).mpr ⟨a, ha, g, hg, rfl⟩⟩
    rw [botA, Submodule.mem_bot] at hz'
    exact hz'
  -- counting
  have hVρ : finrank F Vρ + finrank F U = finrank F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) := by
    have hdim := ρ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr topRow_surjective, finrank_top] at hdim
    change finrank F U + finrank F Vρ = finrank F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) at hdim
    omega
  have hJE : finrank F JE = finrank F Vρ + finrank F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) := by
    rw [← (Submodule.equivMapOfInjective Φ hΦinj _).finrank_eq,
      (Submodule.prodEquiv Vρ ⊤).finrank_eq, Module.finrank_prod, finrank_top]
  have hU : 0 < finrank F U := Module.finrank_pos
  have hcount : KT.card + KA.card + KB.card = finrank F JE := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq LB JE
    rw [supE, botB, finrank_bot, finrank_top] at h
    rw [finrank_top] at dimT
    omega
  have hd1 : Disjoint w KT := disjoint_left.mpr fun _ hi hj => (mem_compl.mp (hKT hj)) hi
  have hd2 : Disjoint (w ∪ KT) KA :=
    disjoint_left.mpr fun _ hi hj => (mem_compl.mp (hKA hj)) hi
  have hd3 : Disjoint (w ∪ KT ∪ KA) KB :=
    disjoint_left.mpr fun _ hi hj => (mem_compl.mp (hKB hj)) hi
  have hKcard : (w ∪ KT ∪ KA ∪ KB).card = w.card + KT.card + KA.card + KB.card := by
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  -- the final substitution
  obtain ⟨σ', hσ'⟩ := exists_retraction_of_sup_eq_top LB JE supE
  let ιB : B × B →ₗ[F] ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) :=
    LinearMap.prodMap (LinearMap.inr F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) B) (LinearMap.inr F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) B)
  let σ := σ'.comp ιB
  obtain ⟨eW, heW⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let q : U →ₗ[F] B := (bW.constr F fun i : w => (c i).2).comp eW
  let π : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B →ₗ[F] B := LinearMap.snd F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) B - q.comp (ρ.comp (LinearMap.fst F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) B))
  have hwkill (i : w) : π (c i) = 0 := by
    have he : eW (vv i) = bW i := by
      rw [← show (bW i : U) = vv i from Basis.coe_span_apply hwlin i]
      exact LinearMap.congr_fun heW (bW i)
    change (c i).2 - (bW.constr F fun j : w => (c j).2) (eW (vv i)) = 0
    rw [he, Basis.constr_basis, sub_self]
  have hσL (z : B × B) : σ z ∈ LB := (hσ' (ιB z)).1
  refine ⟨r - (w ∪ KT ∪ KA ∪ KB).card,
    QuadraticAlgorithmWithin.of_kill hc σ π (fun x y => ?_) (w ∪ KT ∪ KA ∪ KB) (fun t ht => ?_), ?_⟩
  · obtain ⟨-, hJm⟩ := hσ' (ιB (x, y))
    obtain ⟨a, ha, g, -, hdec⟩ := (memJ Vρ ⊤ _).mp hJm
    have hσxy : σ (x, y) = ((-a, x), (-g, y)) := by
      have he : σ' (ιB (x, y)) = ιB (x, y) - ((a, 0), (g, 0)) := by
        rw [← hdec]
        abel
      change σ' (ιB (x, y)) = _
      rw [he]
      change (((0, x), (0, y)) : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) - ((a, 0), (g, 0)) = _
      simp only [Prod.mk_sub_mk, zero_sub, sub_zero]
    rw [hσxy]
    simp only [LinearMap.mul_apply']
    change x * y = x * y - q (ρ (-a * -g))
    rw [topRow_mul_zero _ _ (by rw [map_neg, LinearMap.mem_ker.mp ha, neg_zero]), map_zero,
      sub_zero]
  · rcases mem_union.mp ht with ht | htB
    · rcases mem_union.mp ht with ht | htA
      · rcases mem_union.mp ht with htw | htT
        · exact Or.inr (Or.inr (hwkill ⟨t, htw⟩))
        · rcases killT t htT with h0 | h0
          · exact Or.inl fun z => h0 _ (hLA (hLB (hσL z)))
          · exact Or.inr (Or.inl fun z => h0 _ (hLA (hLB (hσL z))))
      · rcases killA t htA with h0 | h0
        · exact Or.inl fun z => h0 _ (hLB (hσL z))
        · exact Or.inr (Or.inl fun z => h0 _ (hLB (hσL z)))
    · rcases killB t htB with h0 | h0
      · exact Or.inl fun z => h0 _ (hσL z)
      · exact Or.inr (Or.inl fun z => h0 _ (hσL z))
  · have h1 := card_le_univ (w ∪ KT ∪ KA ∪ KB)
    rw [Fintype.card_fin] at h1
    omega

end Matrix

/-! ### The Alder–Strassen bound -/

section AlderStrassen


variable (F : Type*) [Field F]

private def piFinSuccAlgEquiv {n : ℕ} (A : Fin (n + 1) → Type u) [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] : (∀ i, A i) ≃ₐ[F] A 0 × (∀ i : Fin n, A i.succ) where
  toFun x := (x 0, Fin.tail x)
  invFun x := Fin.cons x.1 x.2
  left_inv x := Fin.cons_self_tail x
  right_inv x := Prod.ext (Fin.cons_zero x.1 x.2) (Fin.tail_cons x.1 x.2)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- A simple factor `A` of `A × B` removes `2 dim A - 1` products of a quadratic algorithm for
the multiplication. -/
theorem QuadraticAlgorithmWithin.prod_simple (B : Type*) [Ring B] [Algebra F B]
    [Module.Finite F B] {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [IsSimpleRing A]
    {r : ℕ} (h : QuadraticAlgorithmWithin (LinearMap.mul F (A × B)) r) :
    ∃ r', QuadraticAlgorithmWithin (LinearMap.mul F B) r' ∧ r' + (2 * finrank F A - 1) ≤ r := by
  have : IsArtinianRing A := isArtinian_of_tower F (inferInstance : IsArtinian F A)
  obtain ⟨n, hn, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F A
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.out
  rw [e.toLinearEquiv.finrank_eq]
  exact matrix_factor_quadratic k B (h.congr_mul (e.prodCongr AlgEquiv.refl))

/-- The contributions of finitely many simple factors add up in every quadratic algorithm for
the multiplication of their product. -/
theorem QuadraticAlgorithmWithin.sum_simple_le {n : ℕ} (A : Fin n → Type u) [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] [∀ i, Module.Finite F (A i)] [∀ i, IsSimpleRing (A i)] {r : ℕ}
    (h : QuadraticAlgorithmWithin (LinearMap.mul F (∀ i, A i)) r) :
    (∑ i, (2 * finrank F (A i) - 1)) ≤ r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    obtain ⟨r', hr', hle⟩ := QuadraticAlgorithmWithin.prod_simple F (∀ i : Fin n, A i.succ)
      (h.congr_mul (piFinSuccAlgEquiv F A))
    have h' := ih (fun i => A i.succ) hr'
    rw [Fin.sum_univ_succ]
    omega

private theorem alderStrassen_of_semisimple (A : Type u) [Ring A] [Algebra F A]
    [Module.Finite F A] [IsSemisimpleRing A] {r : ℕ}
    (h : QuadraticAlgorithmWithin (LinearMap.mul F A) r) :
    2 * finrank F A - Nat.card (MaximalTwoSidedIdeal A) ≤ r := by
  classical
  obtain ⟨n, D, d, _, _, _, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F A
  let S (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) (D i)
  let dimNonzero (i : Fin n) : NeZero (d i) := hd i
  let E := e.toRingEquiv.mapTwoSidedIdeal
  let eq := E.toEquiv.subtypeEquiv (fun I => (E.isCoatom_iff I).symm)
  let equiv := (maximalTwoSidedIdealPiEquiv S).trans eq.symm
  have hn : Nat.card (MaximalTwoSidedIdeal A) = n := by
    rw [← Nat.card_congr equiv, Nat.card_fin]
  rw [hn, e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  have hp (i : Fin n) : 1 ≤ 2 * finrank F (S i) := by
    have h := Module.finrank_pos (R := F) (M := S i)
    omega
  have hs := QuadraticAlgorithmWithin.sum_simple_le F S (h.congr_mul e)
  rw [Finset.sum_tsub_distrib univ (fun i _ => hp i), ← Finset.mul_sum] at hs
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using hs

variable (A : Type u) [Ring A] [Algebra F A] [Module.Finite F A]

/-- The Alder–Strassen bound for quadratic algorithms: every quadratic algorithm for the
multiplication of `A` uses at least `2 dim A - t` products, where `t` is the number of maximal
two-sided ideals. -/
theorem QuadraticAlgorithmWithin.alderStrassen {r : ℕ}
    (h : QuadraticAlgorithmWithin (LinearMap.mul F A) r) :
    2 * finrank F A - Nat.card (MaximalTwoSidedIdeal A) ≤ r := by
  have : IsArtinianRing A := isArtinian_of_tower F (inferInstance : IsArtinian F A)
  let I := Ring.jacobson A
  have hI : IsNilpotent I := IsSemiprimaryRing.isNilpotent
  let e := maximalTwoSidedIdealQuotientEquiv I hI
  obtain ⟨r', hr', hle⟩ := h.quotient_of_isNilpotent I hI
  have hq := alderStrassen_of_semisimple F (A ⧸ I) hr'
  have he := Nat.card_congr e
  have hdim := (I.restrictScalars F).finrank_quotient_add_finrank
  change finrank F (A ⧸ I) + finrank F (I.restrictScalars F) = finrank F A at hdim
  omega

/-- The Alder–Strassen bound for the number of products of quadratic algorithms. -/
theorem quadraticComplexity_alderStrassen :
    2 * finrank F A - Nat.card (MaximalTwoSidedIdeal A) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) :=
  le_quadraticComplexity_of_forall _ fun _ h => QuadraticAlgorithmWithin.alderStrassen F A h

/-- The Alder–Strassen bound for the number of products of straight-line programs. -/
theorem multiplicativeComplexity_alderStrassen :
    2 * finrank F A - Nat.card (MaximalTwoSidedIdeal A) ≤
      multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) :=
  le_multiplicativeComplexity_of_forall _ fun _ h => QuadraticAlgorithmWithin.alderStrassen F A h

/-- A finite-dimensional simple algebra needs at least twice its dimension minus one products in
a quadratic algorithm. -/
theorem quadraticComplexity_alderStrassen_simple [IsSimpleRing A] :
    2 * finrank F A - 1 ≤ quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  simpa only [natCard_maximalTwoSidedIdeal_simple] using quadraticComplexity_alderStrassen F A

/-- A finite-dimensional simple algebra needs at least twice its dimension minus one products in
a straight-line program. -/
theorem multiplicativeComplexity_alderStrassen_simple [IsSimpleRing A] :
    2 * finrank F A - 1 ≤ multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  simpa only [natCard_maximalTwoSidedIdeal_simple] using multiplicativeComplexity_alderStrassen F A

/-- An algebra with exactly one maximal two-sided ideal needs at least twice its dimension minus
one products in a quadratic algorithm. -/
theorem quadraticComplexity_alderStrassen_of_natCard_eq_one
    (h : Nat.card (MaximalTwoSidedIdeal A) = 1) :
    2 * finrank F A - 1 ≤ quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  simpa only [h] using quadraticComplexity_alderStrassen F A

/-- An algebra with exactly one maximal two-sided ideal needs at least twice its dimension minus
one products in a straight-line program. -/
theorem multiplicativeComplexity_alderStrassen_of_natCard_eq_one
    (h : Nat.card (MaximalTwoSidedIdeal A) = 1) :
    2 * finrank F A - 1 ≤ multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  simpa only [h] using multiplicativeComplexity_alderStrassen F A

/-- A finite-dimensional local algebra, commutative or not, needs at least twice its dimension
minus one products in a quadratic algorithm. -/
theorem quadraticComplexity_alderStrassen_local [IsLocalRing A] :
    2 * finrank F A - 1 ≤ quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  have : IsArtinianRing A := isArtinian_of_tower F (inferInstance : IsArtinian F A)
  exact quadraticComplexity_alderStrassen_of_natCard_eq_one F A
    (natCard_maximalTwoSidedIdeal_of_isLocalRing A)

/-- A finite-dimensional local algebra, commutative or not, needs at least twice its dimension
minus one products in a straight-line program. -/
theorem multiplicativeComplexity_alderStrassen_local [IsLocalRing A] :
    2 * finrank F A - 1 ≤ multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  have : IsArtinianRing A := isArtinian_of_tower F (inferInstance : IsArtinian F A)
  exact multiplicativeComplexity_alderStrassen_of_natCard_eq_one F A
    (natCard_maximalTwoSidedIdeal_of_isLocalRing A)

/-- The contributions of finitely many simple factors add up for quadratic algorithms. -/
theorem sum_simple_le_quadraticComplexity {n : ℕ} (A : Fin n → Type u) [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] [∀ i, Module.Finite F (A i)] [∀ i, IsSimpleRing (A i)] :
    (∑ i, (2 * finrank F (A i) - 1)) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F (∀ i, A i))) :=
  le_quadraticComplexity_of_forall _ fun _ h => QuadraticAlgorithmWithin.sum_simple_le F A h

/-- The contributions of finitely many simple factors add up for straight-line programs. -/
theorem sum_simple_le_multiplicativeComplexity {n : ℕ} (A : Fin n → Type u) [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] [∀ i, Module.Finite F (A i)] [∀ i, IsSimpleRing (A i)] :
    (∑ i, (2 * finrank F (A i) - 1)) ≤
      multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (∀ i, A i))) :=
  le_multiplicativeComplexity_of_forall _ fun _ h => QuadraticAlgorithmWithin.sum_simple_le F A h

/-- The quadratic algorithm with the fewest products for the coordinate polynomials, as a quadratic
algorithm for the map. -/
private theorem quadraticAlgorithmWithin_quadraticComplexity {M N P : Type*} [AddCommGroup M]
    [Module F M] [AddCommGroup N] [Module F N] [AddCommGroup P] [Module F P] [Module.Finite F M]
    [Module.Finite F N] [Module.Finite F P] (f : M →ₗ[F] N →ₗ[F] P) :
    QuadraticAlgorithmWithin f (quadraticComplexity (bilinearPolynomials f)) :=
  quadraticAlgorithmWithin_of_bilinearPolynomials f
    (Nat.sInf_mem (exists_quadraticWithin_bilinearPolynomials f))

/-- A simple factor contributes at least twice its dimension minus one products to a quadratic
algorithm for a product. -/
theorem quadraticComplexity_prod_simple_add_le (B : Type*) [Ring B] [Algebra F B]
    [Module.Finite F B] {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [IsSimpleRing A] :
    quadraticComplexity (bilinearPolynomials (LinearMap.mul F B)) + (2 * finrank F A - 1) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F (A × B))) := by
  obtain ⟨r', hr', hle⟩ :=
    (quadraticAlgorithmWithin_quadraticComplexity F (LinearMap.mul F (A × B))).prod_simple F B
  have h := quadraticComplexity_bilinearPolynomials_le_of_quadraticAlgorithmWithin _ hr'
  omega

/-- A simple factor contributes at least twice its dimension minus one products to a straight-line
program for a product. -/
theorem multiplicativeComplexity_prod_simple_add_le (B : Type*) [Ring B] [Algebra F B]
    [Module.Finite F B] {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [IsSimpleRing A] :
    multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F B)) + (2 * finrank F A - 1) ≤
      multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (A × B))) := by
  rw [multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity,
    multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity]
  exact quadraticComplexity_prod_simple_add_le F B

/-- Passing to the quotient by a nilpotent two-sided ideal `I` removes at least `2 dim I` products of
a quadratic algorithm. -/
theorem quadraticComplexity_quotient_add_two_finrank_le (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I) :
    quadraticComplexity (bilinearPolynomials (LinearMap.mul F (A ⧸ I))) +
        2 * finrank F (I.restrictScalars F) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  obtain ⟨r', hr', hle⟩ :=
    (quadraticAlgorithmWithin_quadraticComplexity F (LinearMap.mul F A)).quotient_of_isNilpotent I hI
  have h := quadraticComplexity_bilinearPolynomials_le_of_quadraticAlgorithmWithin _ hr'
  omega

/-- Passing to the quotient by a nilpotent two-sided ideal `I` removes at least `2 dim I` products of
a straight-line program. -/
theorem multiplicativeComplexity_quotient_add_two_finrank_le (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I) :
    multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (A ⧸ I))) +
        2 * finrank F (I.restrictScalars F) ≤
      multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  rw [multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity,
    multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity]
  exact quadraticComplexity_quotient_add_two_finrank_le F A I hI

end AlderStrassen

end L3


/-! Applying a ring homomorphism to the coefficients of a tensor does not raise the number of
products of quadratic algorithms or of straight-line programs for its coordinate polynomials, so
a field extension does not raise them.

Over an algebraically closed field the traces of the matrix blocks of `A / J(A)` are independent
linear forms that vanish on commutators, so an algebra spanned by `s` elements together with the
commutators `x y - y x` has at most `s` maximal two-sided ideals. In the group algebra of a finite
group `G` the difference `e_g - e_{h g h⁻¹}` is a commutator, so it has at most `k(G)` maximal
two-sided ideals, where `k(G)` is the number of conjugacy classes. With the Alder–Strassen bound
over an algebraic closure, over every field the multiplication of the group algebra of `G` needs
at least `2 |G| - k(G)` products. -/

section L3
open OpenTanuki

open Finset Module MvPolynomial StraightLine


/-! ### Changing the coefficients -/

section Map

variable {R S : Type*} [CommRing R] [CommRing S] {m n k r : ℕ}

/-- The coordinate polynomials of a tensor with mapped coefficients are the mapped coordinate
polynomials. -/
theorem Tensor.bilinearPolynomial_map (φ : R →+* S) (T : Tensor m n k R) (o : Fin k) :
    Tensor.bilinearPolynomial (fun i j o => φ (T i j o) : Tensor m n k S) o =
      MvPolynomial.map φ (T.bilinearPolynomial o) := by
  simp only [Tensor.bilinearPolynomial_eq_sum, map_sum, map_mul, smul_eq_C_mul, map_C, map_X]

/-- A quadratic algorithm stays a quadratic algorithm after mapping its coefficients. -/
theorem Tensor.quadraticWithin_map (φ : R →+* S) {T : Tensor m n k R}
    (h : QuadraticWithin T.bilinearPolynomial r) :
    QuadraticWithin (Tensor.bilinearPolynomial (fun i j o => φ (T i j o) : Tensor m n k S)) r := by
  obtain ⟨a, b, ha, hb, hspan⟩ := h
  refine ⟨fun t => MvPolynomial.map φ (a t), fun t => MvPolynomial.map φ (b t),
    fun t => (ha t).map φ, fun t => (hb t).map φ, fun o => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (hspan o)
  rw [Tensor.bilinearPolynomial_map, ← hc, map_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [smul_eq_C_mul, map_mul, map_mul, map_C, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

/-- Mapping the coefficients does not raise the number of products of a quadratic algorithm. -/
theorem Tensor.quadraticComplexity_map_le (φ : R →+* S) (T : Tensor m n k R) :
    quadraticComplexity (Tensor.bilinearPolynomial (fun i j o => φ (T i j o) : Tensor m n k S)) ≤
      quadraticComplexity T.bilinearPolynomial :=
  quadraticComplexity_le
    (Tensor.quadraticWithin_map φ (Nat.sInf_mem T.exists_quadraticWithin_bilinearPolynomial))

/-- Mapping the coefficients does not raise the number of products of a straight-line program. -/
theorem Tensor.multiplicativeComplexity_map_le (φ : R →+* S) (T : Tensor m n k R) :
    multiplicativeComplexity
        (Tensor.bilinearPolynomial (fun i j o => φ (T i j o) : Tensor m n k S)) ≤
      multiplicativeComplexity T.bilinearPolynomial := by
  rw [Tensor.multiplicativeComplexity_eq_quadraticComplexity,
    Tensor.multiplicativeComplexity_eq_quadraticComplexity]
  exact Tensor.quadraticComplexity_map_le φ T

end Map

/-! ### Maximal two-sided ideals and commutators -/

section Ideals

/-- Over an algebraically closed field `K`, a finite-dimensional algebra spanned by finitely many
elements `s i` together with the commutators has at most as many maximal two-sided ideals as
there are elements `s i`. -/
theorem card_maximalTwoSidedIdeal_le_of_span (K : Type*) [Field K] [IsAlgClosed K] (A : Type u)
    [Ring A] [Algebra K A] [FiniteDimensional K A] {ι : Type*} [Fintype ι] (s : ι → A)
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
`k(G)` maximal two-sided ideals. -/
theorem l3_card_maximalTwoSidedIdeal_monoidAlgebra_le (K : Type*) [Field K] [IsAlgClosed K]
    (G : Type*) [Group G] [Fintype G] :
    Nat.card (MaximalTwoSidedIdeal (MonoidAlgebra K G)) ≤ Nat.card (ConjClasses G) := by
  classical
  let r : ConjClasses G → G := fun c => (ConjClasses.mk_surjective c).choose
  have hr : ∀ c, ConjClasses.mk (r c) = c := fun c => (ConjClasses.mk_surjective c).choose_spec
  let s : ConjClasses G → MonoidAlgebra K G := fun c => MonoidAlgebra.single (r c) 1
  refine (card_maximalTwoSidedIdeal_le_of_span K (MonoidAlgebra K G) s ?_).trans_eq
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

end Ideals

/-! ### Group algebras over every field -/

section GroupAlgebra

variable (F K : Type*) [Field F] [Field K] [Algebra F K] (G : Type*) [Group G] [Fintype G]

/-- A field extension does not raise the number of products of a quadratic algorithm for the
multiplication of a group algebra. -/
theorem quadraticComplexity_monoidAlgebra_map_le :
    quadraticComplexity (bilinearPolynomials (LinearMap.mul K (MonoidAlgebra K G))) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F (MonoidAlgebra F G))) := by
  classical
  let e := Fintype.equivFin G
  rw [quadraticComplexity_bilinearPolynomials_mul ((MonoidAlgebra.basis G K).reindex e),
    quadraticComplexity_bilinearPolynomials_mul ((MonoidAlgebra.basis G F).reindex e),
    structureTensor_monoidAlgebra, structureTensor_monoidAlgebra]
  have h := Tensor.quadraticComplexity_map_le (algebraMap F K)
    (Tensor.groupAlgebra e : Tensor _ _ _ F)
  convert h using 3
  funext i j o
  simp only [Tensor.groupAlgebra, Tensor.twistedGroup]
  split_ifs <;> simp

/-- Over every field, a quadratic algorithm for the multiplication of the group algebra of a
finite group `G` needs at least `2 |G| - k(G)` products. -/
theorem two_mul_card_sub_le_quadraticComplexity_monoidAlgebra :
    2 * Nat.card G - Nat.card (ConjClasses G) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F (MonoidAlgebra F G))) := by
  have h1 := quadraticComplexity_alderStrassen (AlgebraicClosure F)
    (MonoidAlgebra (AlgebraicClosure F) G)
  have h2 := l3_card_maximalTwoSidedIdeal_monoidAlgebra_le (AlgebraicClosure F) G
  have h3 := quadraticComplexity_monoidAlgebra_map_le F (AlgebraicClosure F) G
  have h4 := finrank_monoidAlgebra (AlgebraicClosure F) G
  omega

/-- Over every field, a straight-line program for the multiplication of the group algebra of a
finite group `G` needs at least `2 |G| - k(G)` products. -/
theorem two_mul_card_sub_le_multiplicativeComplexity_monoidAlgebra :
    2 * Nat.card G - Nat.card (ConjClasses G) ≤
      multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (MonoidAlgebra F G))) := by
  rw [multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity]
  exact two_mul_card_sub_le_quadraticComplexity_monoidAlgebra F G

end GroupAlgebra

end L3


open OpenTanuki StraightLine SparseDecomposition

section Bridges

variable {F : Type*} [Field F] {m d : ℕ}

/-- The integer structure constants `Tz` read through the identification `Fin d = Fin m`. -/
def castTable (Tz : Tensor m m m ℤ) (h : d = m) : Fin d → Fin d → Fin d → ℤ :=
  fun i j k => Tz (Fin.cast h i) (Fin.cast h j) (Fin.cast h k)

theorem rank_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    bilinearRank (LinearMap.mul F (StructAlg F T)) =
      tensorRank (Tensor.structureConstants (R := F) (castTable Tz h)) := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.algebraRank_structAlg _

theorem border_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    bilinearBorderRank (LinearMap.mul F (StructAlg F T)) =
      borderRank (Tensor.structureConstants (R := F) (castTable Tz h)) := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.bilinearBorderRank_structAlg _

theorem quad_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    StraightLine.quadraticComplexity (bilinearPolynomials (LinearMap.mul F (StructAlg F T))) =
      StraightLine.quadraticComplexity
        (Tensor.structureConstants (R := F) (castTable Tz h)).bilinearPolynomial := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.quadraticComplexity_bilinearPolynomials_structAlg _

theorem mult_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    StraightLine.multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (StructAlg F T))) =
      StraightLine.multiplicativeComplexity
        (Tensor.structureConstants (R := F) (castTable Tz h)).bilinearPolynomial := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.multiplicativeComplexity_bilinearPolynomials_structAlg _

end Bridges
section BasisBridges

variable {F : Type*} [Field F] {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
  [SMulCommClass F A A] [IsScalarTower F A A] [Module.Finite F A] {d : ℕ}

theorem rank_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    bilinearRank (LinearMap.mul F A) = tensorRank (Tensor.structureConstants (R := F) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact algebraRank_eq b

theorem border_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    bilinearBorderRank (LinearMap.mul F A) = borderRank (Tensor.structureConstants (R := F) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact bilinearBorderRank_mul_eq b

theorem quad_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    StraightLine.quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) =
      StraightLine.quadraticComplexity (Tensor.structureConstants (R := F) c).bilinearPolynomial := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact quadraticComplexity_bilinearPolynomials_mul b

theorem mult_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    StraightLine.multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) =
      StraightLine.multiplicativeComplexity (Tensor.structureConstants (R := F) c).bilinearPolynomial := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact multiplicativeComplexity_bilinearPolynomials_mul b

end BasisBridges

section RingBridges

variable {R : Type*} [CommRing R] [StrongRankCondition R] {A : Type*} [NonUnitalNonAssocRing A]
  [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [Module.Free R A] [Module.Finite R A]
  {d : ℕ}

theorem rank_bridge_basis_ring (b : Module.Basis (Fin d) R A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : R)) :
    bilinearRank (LinearMap.mul R A) = tensorRank (Tensor.structureConstants (R := R) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := R) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact algebraRank_eq b

end RingBridges

/-- The elements of `S_3` in a fixed order. -/
def ofIdx : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1]

/-- The position of an element of `S_3` in that order. -/
def toIdx (g : Equiv.Perm (Fin 3)) : Fin 6 :=
  if g = ofIdx 0 then 0 else if g = ofIdx 1 then 1 else if g = ofIdx 2 then 2 else
    if g = ofIdx 3 then 3 else if g = ofIdx 4 then 4 else 5

/-- A numbering of `S_3`. -/
def eS3 : Equiv.Perm (Fin 3) ≃ Fin 6 where
  toFun := toIdx
  invFun := ofIdx
  left_inv := by
    show ∀ g, ofIdx (toIdx g) = g
    decide
  right_inv := by
    show ∀ i, toIdx (ofIdx i) = i
    decide

/-- The integer multiplication table of `S_3`. -/
abbrev cT : Fin 6 → Fin 6 → Fin 6 → ℤ := Structures.tableTensor ℤ eS3

theorem hcast (F : Type*) [CommRing F] (i j k : Fin 6) :
    structureTensor (Structures.MagmaAlgebra.basis F (Equiv.Perm (Fin 3)) eS3) i j k = (cT i j k : F) := by
  rw [Structures.structureTensor_magmaAlgebra_basis]
  simp only [Structures.tableTensor, cT]
  split_ifs <;> simp

/-- In characteristic `2`, the group algebra of `S_3` over an algebraically closed field has at
most two maximal two-sided ideals: modulo commutators and the square-zero elements `e_t - 1` for the
transpositions `t`, it is spanned by `1` and a `3`-cycle. -/
theorem tcount2 (K : Type) [Field K] [IsAlgClosed K] [CharP K 2] :
    Nat.card (MaximalTwoSidedIdeal (MonoidAlgebra K (Equiv.Perm (Fin 3)))) ≤ 2 := by
  classical
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let W : Submodule K (MonoidAlgebra K (Equiv.Perm (Fin 3))) :=
    Submodule.span K ({z | ∃ x y : MonoidAlgebra K (Equiv.Perm (Fin 3)), z = x * y - y * x} ∪
      {MonoidAlgebra.single (Equiv.swap 0 1) 1 - 1, MonoidAlgebra.single (Equiv.swap 0 2) 1 - 1,
        MonoidAlgebra.single (Equiv.swap 1 2) 1 - 1})
  have h := card_maximalTwoSidedIdeal_le_of_trace K (MonoidAlgebra K (Equiv.Perm (Fin 3)))
    ![1, MonoidAlgebra.single c 1] W ?_ ?_
  · simpa using h
  · intro d φ w hw
    have hlin : W ≤ LinearMap.ker ((Matrix.traceLinearMap (Fin d) K K) ∘ₗ φ.toLinearMap) := by
      rw [Submodule.span_le]
      rintro z (⟨x, y, rfl⟩ | hz)
      · simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
          AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply, map_sub, map_mul]
        rw [Matrix.trace_mul_comm, sub_self]
      · have hg : ∃ g : Equiv.Perm (Fin 3), g ^ 2 = 1 ∧ z = MonoidAlgebra.single g 1 - 1 := by
          rcases hz with hz | hz | hz
          · exact ⟨Equiv.swap 0 1, by decide, hz⟩
          · exact ⟨Equiv.swap 0 2, by decide, hz⟩
          · exact ⟨Equiv.swap 1 2, by decide, hz⟩
        obtain ⟨g, hg3, rfl⟩ := hg
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
          AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply]
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd; simp [Matrix.trace]
        · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          have hnil : IsNilpotent (φ (MonoidAlgebra.single g 1 - 1)) := by
            refine ⟨2 ^ 1, ?_⟩
            rw [map_sub, map_one, sub_pow_char_pow_of_commute (p := 2) (n := 1) (Commute.one_right _),
              one_pow, ← map_pow, MonoidAlgebra.single_pow, one_pow, pow_one, hg3,
              ← MonoidAlgebra.one_def, map_one, sub_self]
          exact (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    exact LinearMap.mem_ker.mp (hlin hw)
  · refine top_unique ?_
    rw [← (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) K).span_eq, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    rw [MonoidAlgebra.basis_apply, SetLike.mem_coe]
    have hcls : g = 1 ∨ g = c ∨ (∃ h : Equiv.Perm (Fin 3), g = h * c * h⁻¹) ∨ g = Equiv.swap 0 1 ∨
        g = Equiv.swap 0 2 ∨ g = Equiv.swap 1 2 := by
      revert g; decide
    have h1 : (1 : MonoidAlgebra K (Equiv.Perm (Fin 3))) ∈
        Submodule.span K (Set.range ![1, MonoidAlgebra.single c 1]) ⊔ W :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨0, rfl⟩)
    have hs : (MonoidAlgebra.single c 1 : MonoidAlgebra K (Equiv.Perm (Fin 3))) ∈
        Submodule.span K (Set.range ![1, MonoidAlgebra.single c 1]) ⊔ W :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨1, rfl⟩)
    rcases hcls with rfl | rfl | ⟨h, rfl⟩ | rfl | rfl | rfl
    · rw [← MonoidAlgebra.one_def]; exact h1
    · exact hs
    · have hcomm : MonoidAlgebra.single (h * c * h⁻¹) (1 : K) =
          MonoidAlgebra.single c 1 + (MonoidAlgebra.single (h * c) 1 * MonoidAlgebra.single h⁻¹ 1 -
            MonoidAlgebra.single h⁻¹ 1 * MonoidAlgebra.single (h * c) 1) := by
        simp only [MonoidAlgebra.single_mul_single, mul_one, inv_mul_cancel_left]
        abel
      rw [hcomm]
      exact Submodule.add_mem _ hs (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨_, _, rfl⟩)))
    · have hm : MonoidAlgebra.single (Equiv.swap 0 1) (1 : K) - 1 ∈ W := Submodule.subset_span (Or.inr (by simp))
      have := Submodule.add_mem _ h1 (Submodule.mem_sup_right hm)
      simpa using this
    · have hm : MonoidAlgebra.single (Equiv.swap 0 2) (1 : K) - 1 ∈ W := Submodule.subset_span (Or.inr (by simp))
      have := Submodule.add_mem _ h1 (Submodule.mem_sup_right hm)
      simpa using this
    · have hm : MonoidAlgebra.single (Equiv.swap 1 2) (1 : K) - 1 ∈ W := Submodule.subset_span (Or.inr (by simp))
      have := Submodule.add_mem _ h1 (Submodule.mem_sup_right hm)
      simpa using this
theorem charP2 (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) : CharP R 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact charP_of_card_eq_prime hcard

theorem charP2bar (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    CharP (AlgebraicClosure R) 2 := by
  have := charP2 R hcard
  exact charP_of_injective_algebraMap (algebraMap R (AlgebraicClosure R)).injective 2

theorem coefficient_append_int {ι : Type} [DecidableEq ι] (xs ys : List (ι × ℤ)) (i : ι) :
    coefficient (xs ++ ys) i = coefficient xs i + coefficient ys i := by
  simp only [coefficient, List.map_append, List.sum_append]

theorem coefficient_map_mul_int {ι : Type} [DecidableEq ι] (q : ℤ) (xs : List (ι × ℤ)) (i : ι) :
    coefficient (xs.map fun e => (e.1, q * e.2)) i = q * coefficient xs i := by
  induction xs with
  | nil => simp [coefficient]
  | cons x xs ih =>
    simp only [coefficient, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    split_ifs <;> simp

/-- An integer decomposition of `D T + q E` bounds the tensor rank of `T` over every commutative
ring in which `q` vanishes and `D` is a unit. -/
theorem tensorRank_le_of_check_mod {m n k : ℕ} (T : Tensor m n k ℤ) (D q : ℤ)
    (err : Fin m → Slice n k ℤ) (terms : List (Term m n k ℤ))
    (h : check terms (fun i => StructuredMatMul.denseSlices (fun i j o => D * T i j o) i ++
      (err i).map fun e => (e.1, q * e.2)) = true)
    (S : Type) [CommRing S] (hq : (q : S) = 0) (hD : IsUnit (D : S)) :
    tensorRank (fun i j o => (T i j o : S)) ≤ terms.length := by
  have d := ((ofCheck terms _ h).map (Int.castRingHom S)).smul (hD.unit⁻¹ : Sˣ).val
  have hT : ((hD.unit⁻¹ : Sˣ).val • fun i j o => (Int.castRingHom S) (toTensor (fun i =>
      StructuredMatMul.denseSlices (fun i j o => D * T i j o) i ++
        (err i).map fun e => (e.1, q * e.2)) i j o)) = fun i j o => (T i j o : S) := by
    funext i j o
    have hd : coefficient (StructuredMatMul.denseSlices (fun i j o => D * T i j o) i) (j, o) =
        D * T i j o :=
      congrFun (congrFun (congrFun (StructuredMatMul.toTensor_denseSlices
        (fun i j o => D * T i j o)) i) j) o
    simp only [toTensor, coefficient_append_int, coefficient_map_mul_int, hd, Pi.smul_apply,
      smul_eq_mul, eq_intCast, Int.cast_add, Int.cast_mul, hq, zero_mul, add_zero, ← mul_assoc]
    rw [show ((hD.unit⁻¹ : Sˣ) : S) * (D : S) = 1 from hD.val_inv_mul, one_mul]
  exact tensorRank_le (hT ▸ d)

def terms : List (SparseDecomposition.Term 6 6 6 ℤ) := [
  ⟨[(4, 1), (5, 1)], [(4, 1), (5, 1)], [(4, 1), (5, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (4, 1)], [(0, 1), (2, 1), (3, 1), (4, 1)], [(0, 1), (1, 1), (3, 1), (5, 1)]⟩,
  ⟨[(0, 1), (2, 1), (3, 1), (4, 1)], [(0, 1), (1, 1), (3, 1), (4, 1)], [(0, 1), (1, 1), (2, 1), (5, 1)]⟩,
  ⟨[(0, 1), (2, 1), (3, 1), (5, 1)], [(0, 1), (1, 1), (2, 1), (5, 1)], [(0, 1), (1, 1), (3, 1), (4, 1)]⟩,
  ⟨[(0, 1), (1, 1), (3, 1), (5, 1)], [(0, 1), (2, 1), (3, 1), (5, 1)], [(0, 1), (1, 1), (2, 1), (4, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (5, 1)], [(0, 1), (1, 1), (3, 1), (5, 1)], [(0, 1), (2, 1), (3, 1), (4, 1)]⟩,
  ⟨[(0, 1), (1, 1), (3, 1), (4, 1)], [(0, 1), (1, 1), (2, 1), (4, 1)], [(0, 1), (2, 1), (3, 1), (5, 1)]⟩,
  ⟨[(0, 1), (4, 1), (5, 1)], [(0, 1), (4, 1), (5, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]⟩,
  ⟨[(1, 1), (2, 1), (3, 1)], [(1, 1), (2, 1), (3, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], [(1, 1), (2, 1), (3, 1)]⟩
]

def err : Fin 6 → SparseDecomposition.Slice 6 6 ℤ := ![[((0, 0), 3), ((0, 1), 3), ((0, 2), 3), ((0, 3), 3), ((0, 4), 2), ((0, 5), 2), ((1, 0), 2), ((1, 1), 1), ((1, 2), 2), ((1, 3), 2), ((1, 4), 1), ((1, 5), 1), ((2, 0), 2), ((2, 1), 2), ((2, 2), 1), ((2, 3), 2), ((2, 4), 1), ((2, 5), 1), ((3, 0), 2), ((3, 1), 2), ((3, 2), 2), ((3, 3), 1), ((3, 4), 1), ((3, 5), 1), ((4, 0), 2), ((4, 1), 2), ((4, 2), 2), ((4, 3), 2), ((4, 5), 2), ((5, 0), 2), ((5, 1), 2), ((5, 2), 2), ((5, 3), 2), ((5, 4), 2)],
  [((0, 0), 2), ((0, 1), 1), ((0, 2), 2), ((0, 3), 2), ((0, 4), 1), ((0, 5), 1), ((1, 0), 1), ((1, 1), 1), ((1, 2), 2), ((1, 3), 2), ((1, 4), 1), ((1, 5), 1), ((2, 0), 2), ((2, 1), 2), ((2, 2), 2), ((2, 3), 2), ((2, 4), 1), ((2, 5), 1), ((3, 0), 2), ((3, 1), 2), ((3, 2), 2), ((3, 3), 2), ((3, 4), 1), ((3, 5), 1), ((4, 0), 1), ((4, 1), 1), ((4, 2), 1), ((4, 3), 1), ((4, 5), 1), ((5, 0), 1), ((5, 1), 1), ((5, 2), 1), ((5, 3), 1), ((5, 4), 1)],
  [((0, 0), 2), ((0, 1), 2), ((0, 2), 1), ((0, 3), 2), ((0, 4), 1), ((0, 5), 1), ((1, 0), 2), ((1, 1), 2), ((1, 2), 2), ((1, 3), 2), ((1, 4), 1), ((1, 5), 1), ((2, 0), 1), ((2, 1), 2), ((2, 2), 1), ((2, 3), 2), ((2, 4), 1), ((2, 5), 1), ((3, 0), 2), ((3, 1), 2), ((3, 2), 2), ((3, 3), 2), ((3, 4), 1), ((3, 5), 1), ((4, 0), 1), ((4, 1), 1), ((4, 2), 1), ((4, 3), 1), ((4, 5), 1), ((5, 0), 1), ((5, 1), 1), ((5, 2), 1), ((5, 3), 1), ((5, 4), 1)],
  [((0, 0), 2), ((0, 1), 2), ((0, 2), 2), ((0, 3), 1), ((0, 4), 1), ((0, 5), 1), ((1, 0), 2), ((1, 1), 2), ((1, 2), 2), ((1, 3), 2), ((1, 4), 1), ((1, 5), 1), ((2, 0), 2), ((2, 1), 2), ((2, 2), 2), ((2, 3), 2), ((2, 4), 1), ((2, 5), 1), ((3, 0), 1), ((3, 1), 2), ((3, 2), 2), ((3, 3), 1), ((3, 4), 1), ((3, 5), 1), ((4, 0), 1), ((4, 1), 1), ((4, 2), 1), ((4, 3), 1), ((4, 5), 1), ((5, 0), 1), ((5, 1), 1), ((5, 2), 1), ((5, 3), 1), ((5, 4), 1)],
  [((0, 0), 2), ((0, 1), 2), ((0, 2), 2), ((0, 3), 2), ((0, 5), 2), ((1, 0), 1), ((1, 1), 1), ((1, 2), 1), ((1, 3), 1), ((1, 5), 1), ((2, 0), 1), ((2, 1), 1), ((2, 2), 1), ((2, 3), 1), ((2, 5), 1), ((3, 0), 1), ((3, 1), 1), ((3, 2), 1), ((3, 3), 1), ((3, 5), 1), ((4, 0), 2), ((4, 1), 2), ((4, 2), 2), ((4, 3), 2), ((4, 4), 1), ((4, 5), 2), ((5, 1), 1), ((5, 2), 1), ((5, 3), 1), ((5, 4), 1), ((5, 5), 1)],
  [((0, 0), 2), ((0, 1), 2), ((0, 2), 2), ((0, 3), 2), ((0, 4), 2), ((1, 0), 1), ((1, 1), 1), ((1, 2), 1), ((1, 3), 1), ((1, 4), 1), ((2, 0), 1), ((2, 1), 1), ((2, 2), 1), ((2, 3), 1), ((2, 4), 1), ((3, 0), 1), ((3, 1), 1), ((3, 2), 1), ((3, 3), 1), ((3, 4), 1), ((4, 1), 1), ((4, 2), 1), ((4, 3), 1), ((4, 4), 1), ((4, 5), 1), ((5, 0), 2), ((5, 1), 2), ((5, 2), 2), ((5, 3), 2), ((5, 4), 2), ((5, 5), 1)]]

/-- The cast of the table over a field of characteristic `2` has rank at most `10`. -/
theorem upper2 (R : Type) [Field R] [CharP R 2] : tensorRank (Tensor.structureConstants (R := R) cT) ≤ 10 :=
  (tensorRank_le_of_check_mod cT 1 2 err terms (by decide +kernel) R (by push_cast; exact CharTwo.two_eq_zero)
    (by simp)).trans (by decide)

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.groupAlgebraMultiplication (Catalogue.SymmetricGroups 3) R)) = 10 := by
  have := charP2 R hcard
  have := charP2bar R hcard
  apply le_antisymm
  · unfold Catalogue.groupAlgebraMultiplication
    rw [quad_bridge_basis (Structures.MagmaAlgebra.basis R (Equiv.Perm (Fin 3)) eS3) cT (hcast R)]
    exact (Tensor.quadraticComplexity_le_tensorRank _).trans (upper2 R)
  · have h1 := quadraticComplexity_alderStrassen (AlgebraicClosure R) (MonoidAlgebra (AlgebraicClosure R) (Equiv.Perm (Fin 3)))
    have h2 := tcount2 (AlgebraicClosure R)
    have h3 := quadraticComplexity_monoidAlgebra_map_le R (AlgebraicClosure R) (Equiv.Perm (Fin 3))
    have h4 := finrank_monoidAlgebra (AlgebraicClosure R) (Equiv.Perm (Fin 3))
    have h5 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
    show 10 ≤ quadraticComplexity (bilinearPolynomials (LinearMap.mul R (MonoidAlgebra R (Equiv.Perm (Fin 3)))))
    omega

end GroupAlgebras.R003408