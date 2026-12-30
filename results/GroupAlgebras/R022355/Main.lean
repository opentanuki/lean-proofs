import Catalogue.GroupAlgebras
import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Standard.MonoidAlgebraBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finite.Basic

namespace GroupAlgebras.R022355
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

/-- The extraspecial group `(a, b, c)` of order `p^{2m+1}` and exponent `p` has at most
`p^{2m} - 1 + p` conjugacy classes: the central elements `(0, 0, c)` are singletons, and every
other class is determined by `(a, b)`, because conjugation shifts `c` by `∑ (a'_i b_i - a_i b'_i)`,
which takes every value. -/
theorem card_conjClasses_extraspecial_le (p m : ℕ) [Fact p.Prime] :
    Nat.card (ConjClasses (ExtraspecialGroup p m)) ≤ p ^ (2 * m) - 1 + p := by
  classical
  let f : ExtraspecialGroup p m → ((Fin m → ZMod p) × (Fin m → ZMod p)) × ZMod p :=
    fun g => ((g.a, g.b), if (g.a, g.b) = 0 then g.c else 0)
  have hab : ∀ c g : ExtraspecialGroup p m, (c * g * c⁻¹).a = g.a ∧ (c * g * c⁻¹).b = g.b := by
    intro c g
    constructor
    · simp only [ExtraspecialGroup.mul_a, ExtraspecialGroup.inv_a]; abel
    · simp only [ExtraspecialGroup.mul_b, ExtraspecialGroup.inv_b]; abel
  have hcen : ∀ c g : ExtraspecialGroup p m, g.a = 0 → g.b = 0 → c * g * c⁻¹ = g := by
    intro c g ha hb
    have h := (ExtraspecialGroup.mem_center_iff g).mpr ⟨ha, hb⟩ c
    rw [← h, mul_assoc, mul_inv_cancel, mul_one]
  have hf : ∀ g g' : ExtraspecialGroup p m, IsConj g g' → f g = f g' := by
    intro g g' h
    obtain ⟨c, rfl⟩ := isConj_iff.mp h
    obtain ⟨ha, hb⟩ := hab c g
    by_cases h0 : g.a = 0 ∧ g.b = 0
    · rw [hcen c g h0.1 h0.2]
    · have h0' : ¬ ((g.a, g.b) = 0) := fun hz => h0 ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
      simp only [f, ha, hb, h0', ite_false]
  let Φ : ConjClasses (ExtraspecialGroup p m) → ((Fin m → ZMod p) × (Fin m → ZMod p)) × ZMod p :=
    Quotient.lift f (fun g g' h => hf g g' h)
  have hΦ : ∀ g, Φ (ConjClasses.mk g) = f g := fun _ => rfl
  have hinj : Function.Injective Φ := by
    intro x y hxy
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
    obtain ⟨g', rfl⟩ := ConjClasses.mk_surjective y
    rw [hΦ, hΦ] at hxy
    simp only [f, Prod.mk.injEq] at hxy
    obtain ⟨⟨ha, hb⟩, hc⟩ := hxy
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    by_cases h0 : g.a = 0 ∧ g.b = 0
    · have h0' : (g.a, g.b) = 0 := Prod.ext h0.1 h0.2
      have h0'' : (g'.a, g'.b) = 0 := by rw [← ha, ← hb]; exact h0'
      have e1 : (if (g.a, g.b) = 0 then g.c else 0) = g.c := by simp [h0']
      have e2 : (if (g'.a, g'.b) = 0 then g'.c else 0) = g'.c := by simp [h0'']
      rw [e1, e2] at hc
      have : g = g' := by
        cases g; cases g'
        simp only at ha hb hc
        rw [ha, hb, hc]
      rw [this]
    · -- a conjugator shifting the central coordinate by `g'.c - g.c`
      have hcomm : ∀ h : ExtraspecialGroup p m, h * g * h⁻¹ =
          ⟨0, 0, ∑ i, (h.a i * g.b i - g.a i * h.b i)⟩ * g := by
        intro h
        rw [← ExtraspecialGroup.commutator_eq h g]
        group
      have hc' : ∀ h : ExtraspecialGroup p m, (h * g * h⁻¹).c =
          (∑ i, (h.a i * g.b i - g.a i * h.b i)) + g.c := by
        intro h
        rw [hcomm h, ExtraspecialGroup.mul_c]
        simp
      have hne : ∃ i, g.a i ≠ 0 ∨ g.b i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h0 ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
      obtain ⟨i, hi⟩ := hne
      let Δ := g'.c - g.c
      rcases hi with hai | hbi
      · refine isConj_iff.mpr ⟨⟨0, Pi.single i (-Δ / g.a i), 0⟩, ?_⟩
        ext j
        · rw [(hab _ g).1, ha]
        · rw [(hab _ g).2, hb]
        · rw [hc']
          simp only [Pi.zero_apply, zero_mul, zero_sub, Pi.single_apply, mul_ite, mul_zero,
            Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          field_simp
          simp [Δ]
      · refine isConj_iff.mpr ⟨⟨Pi.single i (Δ / g.b i), 0, 0⟩, ?_⟩
        ext j
        · rw [(hab _ g).1, ha]
        · rw [(hab _ g).2, hb]
        · rw [hc']
          simp only [Pi.zero_apply, mul_zero, sub_zero, Pi.single_apply, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          field_simp
          simp [Δ]
  -- the image lies in two pieces
  let S : Finset (((Fin m → ZMod p) × (Fin m → ZMod p)) × ZMod p) :=
    (Finset.univ.filter (· ≠ 0)) ×ˢ {0} ∪ {0} ×ˢ Finset.univ
  have himg : Finset.univ.image Φ ⊆ S := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective y
    rw [hΦ]
    by_cases h0 : (g.a, g.b) = 0
    · refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩)
      simpa [f] using h0
    · refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨?_, ?_⟩)
      · simpa [f] using h0
      · simp [f, h0]
  have h1 := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h1
  have h2 : S.card ≤ (p ^ (2 * m) - 1) + p := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_singleton,
      Finset.card_univ, ZMod.card, mul_one, one_mul, Finset.filter_ne', Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, ← pow_add, show m + m = 2 * m by ring]
  rw [Nat.card_eq_fintype_card]
  exact h1.trans h2

theorem main (p m : ℕ) [Fact p.Prime] (_hp : p ≠ 2) (_hm : 0 < m) (R : Type) [Field R] :
    (2 * p ^ (2 * m + 1) - p ^ (2 * m) - p + 1) ≤ OpenTanuki.bilinearRank (Catalogue.extraspecialGroupAlgebraMultiplication p m _hp _hm R) := by
  have h := two_mul_card_sub_le_algebraRank R (ExtraspecialGroup p m)
  have hk := card_conjClasses_extraspecial_le p m
  have hG : Nat.card (ExtraspecialGroup p m) = p ^ (2 * m + 1) := by
    rw [Nat.card_eq_fintype_card, ExtraspecialGroup.card_eq]
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hP : p ≤ p ^ (2 * m) := Nat.le_self_pow (by omega) p
  have h1 : p ^ (2 * m) + p ≤ p ^ (2 * m + 1) := by
    rw [pow_succ]
    nlinarith
  show _ ≤ algebraRank R (MonoidAlgebra R (ExtraspecialGroup p m))
  generalize p ^ (2 * m + 1) = X at *
  generalize p ^ (2 * m) = P at *
  omega

end GroupAlgebras.R022355