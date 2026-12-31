import Catalogue.SymmetricGroupAlgebras
import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Standard.MonoidAlgebraBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Cycle.Type
import OpenTanuki.Standard.BlaeserRectangular
import OpenTanuki.RepresentationTheory.CharacterDegrees
import OpenTanuki.Algebra.SimpleRank
import OpenTanuki.Standard.Strassen
import OpenTanuki.Algebra.QuadraticGroupAlgebra

namespace SymmetricGroupAlgebras.R022097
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

theorem rank_main  :
    OpenTanuki.bilinearRank (Catalogue.symmetricGroupAlgebraMultiplication 3 ℂ) = 9 := by
  have hc := card_conjClasses_perm_le 3
  have hl : (partGen 3 3 1).length = 3 := by decide
  have hG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have h1 := two_mul_card_sub_le_algebraRank ℂ (Equiv.Perm (Fin 3))
  obtain ⟨c, hc1, hc2, hc0, hup⟩ := algebraRank_complex_le (Equiv.Perm (Fin 3)) 2 (by rw [hG]; norm_num)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, mmBound, ite_true, ite_false] at hc1 hc2 hup
  show algebraRank ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) = 9
  omega

/-- Over a field, a group algebra with `k(G) ≤ k` whose rank is at most `2|G| - k` needs exactly
`2|G| - k` products in a quadratic algorithm. -/
theorem quad_exact_of_rank (G : Type) [Group G] [Fintype G] (R : Type) [Field R] (k v : ℕ)
    (hk : Nat.card (ConjClasses G) ≤ k) (hv : 2 * Nat.card G - k = v)
    (hrank : OpenTanuki.bilinearRank (LinearMap.mul R (MonoidAlgebra R G)) ≤ v) :
    OpenTanuki.StraightLine.quadraticComplexity
      (OpenTanuki.bilinearPolynomials (LinearMap.mul R (MonoidAlgebra R G))) = v := by
  have h1 := two_mul_card_sub_le_quadraticComplexity_monoidAlgebra R G
  have h2 := quadraticComplexity_bilinearPolynomials_le_bilinearRank
    (LinearMap.mul R (MonoidAlgebra R G))
  omega

theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.symmetricGroupAlgebraMultiplication 3 ℂ)) = 9 := by

  have hc := card_conjClasses_perm_le 3
  have hl : (partGen 3 3 1).length = 3 := by decide
  have hG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  exact quad_exact_of_rank (Equiv.Perm (Fin 3)) ℂ 3 9 (by omega) (by omega) rank_main.le

end SymmetricGroupAlgebras.R022097