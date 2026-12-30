import Catalogue.KiselmanMonoidAlgebras
import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Standard.MonoidAlgebraBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Analysis.Complex.Polynomial.Basic
import Catalogue.Properties.Support.UnprovedAlgebrasRook
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Tensor.KroneckerTransform
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace KiselmanMonoidAlgebras.R004476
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

/-- Over an algebraically closed field of characteristic two, the group algebra of a finite group
of exponent dividing four is local: each `e_g - 1` acts nilpotently in every representation, so
its trace vanishes. -/
theorem card_maximalTwoSidedIdeal_monoidAlgebra_le_one (K : Type*) [Field K] [IsAlgClosed K]
    [CharP K 2] (G : Type*) [Group G] [Fintype G] (hG : ∀ g : G, g ^ 4 = 1) :
    Nat.card (MaximalTwoSidedIdeal (MonoidAlgebra K G)) ≤ 1 := by
  classical
  let W : Submodule K (MonoidAlgebra K G) :=
    Submodule.span K (Set.range fun g : G => MonoidAlgebra.single g (1 : K) - 1)
  have h := card_maximalTwoSidedIdeal_le_of_trace K (MonoidAlgebra K G)
    (fun _ : Unit => (1 : MonoidAlgebra K G)) W ?_ ?_
  · simpa using h
  · intro d φ w hw
    have hlin : W ≤ LinearMap.ker ((Matrix.traceLinearMap (Fin d) K K) ∘ₗ φ.toLinearMap) := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply]
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd; simp [Matrix.trace]
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have hnil : IsNilpotent (φ (MonoidAlgebra.single g 1 - 1)) := by
          refine ⟨2 ^ 2, ?_⟩
          rw [map_sub, map_one, sub_pow_char_pow_of_commute (p := 2) (n := 2) (Commute.one_right _),
            one_pow, ← map_pow, MonoidAlgebra.single_pow, one_pow, show 2 ^ 2 = 4 from rfl, hG g,
            ← MonoidAlgebra.one_def, map_one, sub_self]
        exact (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    exact LinearMap.mem_ker.mp (hlin hw)
  · refine top_unique ?_
    rw [← (MonoidAlgebra.basis G K).span_eq, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    rw [MonoidAlgebra.basis_apply, SetLike.mem_coe]
    have hdec : MonoidAlgebra.single g (1 : K) = 1 + (MonoidAlgebra.single g 1 - 1) := by abel
    rw [hdec]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨(), rfl⟩) (Submodule.subset_span ⟨g, rfl⟩)

/-- A list of representatives that meets every conjugacy class bounds `k(G)`. -/
theorem card_conjClasses_le_of_reps {G : Type*} [Group G] [Finite G] {m : ℕ} (r : Fin m → G)
    (hr : ∀ g : G, ∃ i, ∃ c : G, c * r i * c⁻¹ = g) : Nat.card (ConjClasses G) ≤ m := by
  have hs : Function.Surjective fun i => ConjClasses.mk (r i) := by
    intro x
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
    obtain ⟨i, c, hc⟩ := hr g
    exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨c, hc⟩)⟩
  simpa using Nat.card_le_card_of_surjective _ hs

/-- The multiplication table of Kiselman's monoid `K_3` on its canonical words, listed in
lexicographic order. -/
def kisTable : Fin 18 → Fin 18 → Fin 18 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
    ![1, 1, 2, 3, 4, 5, 2, 7, 8, 9, 3, 11, 12, 4, 14, 15, 5, 17],
    ![2, 7, 7, 8, 8, 9, 2, 7, 8, 9, 3, 11, 12, 3, 11, 12, 5, 17],
    ![3, 11, 12, 12, 11, 12, 5, 17, 17, 17, 5, 17, 17, 3, 11, 12, 5, 17],
    ![4, 14, 15, 15, 14, 15, 5, 17, 17, 17, 5, 17, 17, 4, 14, 15, 5, 17],
    ![5, 17, 17, 17, 17, 17, 5, 17, 17, 17, 5, 17, 17, 5, 17, 17, 5, 17],
    ![6, 7, 7, 8, 8, 9, 6, 7, 8, 9, 10, 11, 12, 10, 11, 12, 16, 17],
    ![7, 7, 7, 8, 8, 9, 7, 7, 8, 9, 8, 11, 12, 8, 11, 12, 9, 17],
    ![8, 11, 12, 12, 11, 12, 9, 17, 17, 17, 9, 17, 17, 8, 11, 12, 9, 17],
    ![9, 17, 17, 17, 17, 17, 9, 17, 17, 17, 9, 17, 17, 9, 17, 17, 9, 17],
    ![10, 11, 12, 12, 11, 12, 16, 17, 17, 17, 16, 17, 17, 10, 11, 12, 16, 17],
    ![11, 11, 12, 12, 11, 12, 12, 17, 17, 17, 12, 17, 17, 11, 11, 12, 12, 17],
    ![12, 17, 17, 17, 17, 17, 12, 17, 17, 17, 12, 17, 17, 12, 17, 17, 12, 17],
    ![13, 14, 15, 15, 14, 15, 16, 17, 17, 17, 16, 17, 17, 13, 14, 15, 16, 17],
    ![14, 14, 15, 15, 14, 15, 15, 17, 17, 17, 15, 17, 17, 14, 14, 15, 15, 17],
    ![15, 17, 17, 17, 17, 17, 15, 17, 17, 17, 15, 17, 17, 15, 17, 17, 15, 17],
    ![16, 17, 17, 17, 17, 17, 16, 17, 17, 17, 16, 17, 17, 16, 17, 17, 16, 17],
    ![17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]]

/-- Kiselman's monoid `K_3` given by its multiplication table. -/
def kisMonoid : ListMonoid (Fin 18) where
  elems := List.finRange 18
  mul := kisTable
  one := 0
  nodup := List.nodup_finRange 18
  one_mem := List.mem_finRange 0
  mul_mem := fun _ _ _ _ => List.mem_finRange _
  one_mul := by decide
  mul_one := by decide
  mul_assoc := by decide

theorem kisMonoid_length : kisMonoid.elems.length = 18 := List.length_finRange

/-- The squares of the elements of `K_3`. -/
def kisSq : Fin 18 → Fin 18 := ![0, 1, 7, 12, 14, 17, 6, 7, 17, 17, 16, 17, 17, 13, 14, 17, 16, 17]

/-- The cubes of the elements of `K_3`, which are idempotent. -/
def kisCube : Fin 18 → Fin 18 := ![0, 1, 7, 17, 14, 17, 6, 7, 17, 17, 16, 17, 17, 13, 14, 17, 16, 17]

/-- The eight idempotents of `K_3`. -/
def kisIdem : Fin 8 → Fin 18 := ![0, 1, 6, 7, 13, 14, 16, 17]

theorem kisTable_get (i : Fin 18) :
    kisMonoid.elems.get (finCongr kisMonoid_length.symm i) = i := by
  apply Fin.ext
  simp [kisMonoid]
  rfl

theorem kisWords_length : (KiselmanMonoidAlgebras.elems 3).length = 18 := by decide

/-- The table agrees with the products of the canonical words. -/
theorem kisTable_words : ∀ i j : Fin 18,
    KiselmanMonoidAlgebras.mul ((KiselmanMonoidAlgebras.elems 3).get (finCongr kisWords_length.symm i))
      ((KiselmanMonoidAlgebras.elems 3).get (finCongr kisWords_length.symm j)) =
      (KiselmanMonoidAlgebras.elems 3).get (finCongr kisWords_length.symm (kisTable i j)) := by
  decide +kernel

/-- In `ℂ[K_3]`, products of basis elements follow the table. -/
theorem kis_mul (i j : Fin 18) :
    kisMonoid.basisOfLength ℂ kisMonoid_length i * kisMonoid.basisOfLength ℂ kisMonoid_length j =
      kisMonoid.basisOfLength ℂ kisMonoid_length (kisTable i j) := by
  rw [ListMonoid.basisOfLength_apply, ListMonoid.basisOfLength_apply,
    ListMonoid.basisOfLength_apply]
  apply kisMonoid.basis_mul_basis ℂ
  rw [kisTable_get, kisTable_get, kisTable_get]
  rfl

/-- An element `x` with `x⁴ = x³` differs from `x³` by a nilpotent element. -/
theorem sub_cube_pow_three {B : Type*} [Ring B] (x : B) (h : x ^ 4 = x ^ 3) :
    (x - x ^ 3) ^ 3 = 0 := by
  have hp : ∀ a : ℕ, x ^ (a + 3) = x ^ 3 := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => rw [show a + 1 + 3 = (a + 3) + 1 by omega, pow_succ, ih, ← pow_succ, h]
  have h5 : x ^ 5 = x ^ 3 := hp 2
  have h7 : x ^ 7 = x ^ 3 := hp 4
  have h9 : x ^ 9 = x ^ 3 := hp 6
  have e : (x - x ^ 3) ^ 3 = x ^ 3 - 3 * x ^ 5 + 3 * x ^ 7 - x ^ 9 := by noncomm_ring
  rw [e, h5, h7, h9]
  noncomm_ring

/-- The rank of `ℂ[K_3]` is at least `2 · 18 - 8 = 28`: every element `m` of `K_3` satisfies
`m⁴ = m³` with `m³` one of the eight idempotents, so in every matrix representation the trace of
`e_m - e_{m³}` vanishes, and the algebra has at most eight maximal two-sided ideals. -/
theorem kis_algebraRank_ge :
    28 ≤ algebraRank ℂ (MonoidAlgebra ℂ kisMonoid.Carrier) := by
  classical
  let b := kisMonoid.basisOfLength ℂ kisMonoid_length
  let W : Submodule ℂ (MonoidAlgebra ℂ kisMonoid.Carrier) :=
    Submodule.span ℂ (Set.range fun i : Fin 18 => b i - b (kisCube i))
  have hsq : ∀ i : Fin 18, kisTable i i = kisSq i := by decide
  have hcube : ∀ i : Fin 18, kisTable (kisSq i) i = kisCube i := by decide
  have h4 : ∀ i : Fin 18, kisTable (kisCube i) i = kisCube i := by decide
  have hid : ∀ i : Fin 18, ∃ j, kisIdem j = kisCube i := by decide
  have hb3 : ∀ i, b i ^ 3 = b (kisCube i) := by
    intro i
    rw [pow_succ, pow_two, kis_mul, hsq, kis_mul, hcube]
  have hb4 : ∀ i, b i ^ 4 = b i ^ 3 := by
    intro i
    rw [pow_succ, hb3, kis_mul, h4]
  have hW : ∀ (d : ℕ) (φ : MonoidAlgebra ℂ kisMonoid.Carrier →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ),
      ∀ w ∈ W, Matrix.trace (φ w) = 0 := by
    intro d φ w hw
    have hle : W ≤ LinearMap.ker ((Matrix.traceLinearMap (Fin d) ℂ ℂ) ∘ₗ φ.toLinearMap) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply]
      have hx4 : φ (b i) ^ 4 = φ (b i) ^ 3 := by rw [← map_pow φ, ← map_pow φ, hb4]
      have hnil : IsNilpotent (φ (b i - b (kisCube i))) := by
        refine ⟨3, ?_⟩
        rw [map_sub, ← hb3, map_pow]
        exact sub_cube_pow_three _ hx4
      exact (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    exact LinearMap.mem_ker.mp (hle hw)
  have hs : Submodule.span ℂ (Set.range fun j : Fin 8 => b (kisIdem j)) ⊔ W = ⊤ := by
    refine top_unique ?_
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hid i
    have hdec : b i = b (kisIdem j) + (b i - b (kisCube i)) := by rw [hj]; abel
    rw [SetLike.mem_coe, hdec]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨j, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)
  have h1 := algebraRank_alderStrassen ℂ (MonoidAlgebra ℂ kisMonoid.Carrier)
  rw [finrank_eq_card_basis b, Fintype.card_fin] at h1
  have h2 := card_maximalTwoSidedIdeal_le_of_trace ℂ (MonoidAlgebra ℂ kisMonoid.Carrier) _ W hW hs
  rw [Fintype.card_fin] at h2
  omega

/-- The structure tensor of `ℂ[K_3]` in the basis of its elements. -/
theorem kis_algebraRank_eq :
    algebraRank ℂ (MonoidAlgebra ℂ kisMonoid.Carrier) =
      tensorRank (fun i j k : Fin 18 => if kisTable i j = k then (1 : ℂ) else 0) := by
  rw [algebraRank_eq (kisMonoid.basisOfLength ℂ kisMonoid_length)]
  congr 1
  funext i j k
  rw [structureTensor_apply, ListMonoid.basisOfLength_repr_mul, kisTable_get, kisTable_get,
    kisTable_get]
  rfl

/-- The catalogue tensor of `ℂ[K_3]` is the table tensor relabeled. -/
theorem kis_tensor_reindex :
    (KiselmanMonoidAlgebras.tensor 3 ℂ).reindex (finCongr kisWords_length.symm)
      (finCongr kisWords_length.symm) (finCongr kisWords_length.symm) =
      fun i j k : Fin 18 => if kisTable i j = k then (1 : ℂ) else 0 := by
  funext i j k
  simp only [Tensor.reindex, KiselmanMonoidAlgebras.tensor, listMonoidTensor]
  rw [kisTable_words i j]
  have hnd : (KiselmanMonoidAlgebras.elems 3).Nodup := by decide
  by_cases h : kisTable i j = k
  · simp [h]
  · have h' : (KiselmanMonoidAlgebras.elems 3).get (finCongr kisWords_length.symm (kisTable i j)) ≠
        (KiselmanMonoidAlgebras.elems 3).get (finCongr kisWords_length.symm k) := by
      intro h''
      exact h (by simpa using (hnd.get_inj_iff).mp h'')
    simp only [h', h, ite_false]

theorem main  :
    28 ≤ OpenTanuki.bilinearRank (Catalogue.kiselmanMonoidMultiplication 3 ℂ) := by
  have h1 := kis_algebraRank_ge
  rw [kis_algebraRank_eq, ← kis_tensor_reindex,
    tensorRank_reindex_eq] at h1
  show 28 ≤ algebraRank ℂ (KiselmanMonoidAlgebras 3 ℂ)
  rw [OpenTanuki.Phase1.algebraRank_structAlg]
  exact h1

end KiselmanMonoidAlgebras.R004476