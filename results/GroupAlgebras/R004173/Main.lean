import Catalogue.GroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import Catalogue.SymmetricGroups
import Catalogue.SymmetricGroupAlgebras
import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Standard.MonoidAlgebraBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Cycle.Type
import OpenTanuki.Standard.BlaeserRectangular
import OpenTanuki.RepresentationTheory.CharacterDegrees
import OpenTanuki.Algebra.SimpleRank

namespace GroupAlgebras.R004173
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

theorem main  :
    45 ≤ OpenTanuki.bilinearRank (Catalogue.groupAlgebraMultiplication (Catalogue.SymmetricGroups 4) ℂ) := by
  have hc := card_conjClasses_perm_le 4
  have hl : (partGen 4 4 1).length = 5 := by decide
  have hG : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  show 45 ≤ algebraRank ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 4)))
  exact le_algebraRank_complex _ 5 45 (by omega) (by omega) (fun t m h1 h2 h3 => by omega)


end GroupAlgebras.R004173