import Catalogue.RookMonoidAlgebras
import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Standard.MonoidAlgebraBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Analysis.Complex.Polynomial.Basic
import Catalogue.Properties.RookMonoidAlgebras

namespace RookMonoidAlgebras.R004359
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

/-- The rook monoid `R_2`. -/
abbrev rookTwo : ListMonoid (List ℕ) := RookMonoidAlgebras.monoid 2

theorem rookTwo_length : rookTwo.elems.length = 7 := by decide

/-- The structure constants of `ℚ[R_2]` in the basis of the seven partial bijections. -/
def rookTable : Tensor 7 7 7 ℚ := fun i j k =>
  if rookTwo.mul (rookTwo.elems.get (finCongr rookTwo_length.symm i))
      (rookTwo.elems.get (finCongr rookTwo_length.symm j)) =
      rookTwo.elems.get (finCongr rookTwo_length.symm k) then 1 else 0

/-- First factors of a decomposition of `ℚ[R_2] ≅ ℚ × M_2(ℚ) × ℚ²` with `1 + 7 + 2` terms. -/
def rookA : Fin 10 → Fin 7 → ℚ :=
  ![![(1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (2 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ), (-1 : ℚ), (1 : ℚ), (1 : ℚ)],
    ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (-1 : ℚ)]]

/-- Second factors. -/
def rookB : Fin 10 → Fin 7 → ℚ :=
  ![![(1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (2 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ), (-1 : ℚ), (1 : ℚ), (1 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (-1 : ℚ)]]

/-- Output vectors. -/
def rookC : Fin 10 → Fin 7 → ℚ :=
  ![![(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(-2 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)],
    ![(-2 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(-2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(-1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(-1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(1 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (1/2 : ℚ)],
    ![(0 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ)]]

theorem rookDecomp : ∀ i j k, rookTable i j k = ∑ t, rookA t i * rookB t j * rookC t k := by
  decide +kernel

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.rookMonoidMultiplication 2 ℂ) = 10 := by
  let b := rookTwo.basisOfLength ℂ rookTwo_length
  have hmul : ∀ i j k : Fin 7, rookTwo.mul (rookTwo.elems.get (finCongr rookTwo_length.symm i))
      (rookTwo.elems.get (finCongr rookTwo_length.symm j)) =
      rookTwo.elems.get (finCongr rookTwo_length.symm k) → b i * b j = b k := by
    intro i j k h
    simp only [b, ListMonoid.basisOfLength_apply]
    exact rookTwo.basis_mul_basis ℂ h
  have hup : algebraRank ℂ (MonoidAlgebra ℂ rookTwo.Carrier) ≤ 10 := by
    rw [algebraRank_eq b]
    have hT : structureTensor b = fun i j k => Rat.castHom ℂ (rookTable i j k) := by
      funext i j k
      rw [structureTensor_apply, ListMonoid.basisOfLength_repr_mul]
      simp only [rookTable]
      split_ifs <;> simp
    rw [hT]
    exact (tensorRank_map_le (Rat.castHom ℂ) rookTable).trans
      (tensorRank_le ⟨rookA, rookB, rookC, rookDecomp⟩)
  have hs : Submodule.span ℂ (Set.range ![b 0, b 2, b 4, b 6]) ⊔
      Submodule.span ℂ {z : MonoidAlgebra ℂ rookTwo.Carrier | ∃ x y, z = x * y - y * x} = ⊤ := by
    refine top_unique ?_
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : b 1 = b 0 + (b 1 * b 2 - b 2 * b 1) := by
      rw [hmul 1 2 1 (by decide), hmul 2 1 0 (by decide)]; abel
    have h3 : b 3 = b 2 + (b 1 * b 5 - b 5 * b 1) := by
      rw [hmul 1 5 3 (by decide), hmul 5 1 2 (by decide)]; abel
    have h5 : b 5 = b 0 + (b 2 * b 5 - b 5 * b 2) := by
      rw [hmul 2 5 5 (by decide), hmul 5 2 0 (by decide)]; abel
    fin_cases i
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨0, rfl⟩)
    · show b 1 ∈ _
      rw [h1]
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.subset_span ⟨_, _, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨1, rfl⟩)
    · show b 3 ∈ _
      rw [h3]
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨1, rfl⟩)
        (Submodule.subset_span ⟨_, _, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨2, rfl⟩)
    · show b 5 ∈ _
      rw [h5]
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.subset_span ⟨_, _, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨3, rfl⟩)
  have h1 := algebraRank_alderStrassen ℂ (MonoidAlgebra ℂ rookTwo.Carrier)
  rw [finrank_eq_card_basis b, Fintype.card_fin] at h1
  have h2 := card_maximalTwoSidedIdeal_le ℂ (MonoidAlgebra ℂ rookTwo.Carrier) _ hs
  rw [Fintype.card_fin] at h2
  show algebraRank ℂ (MonoidAlgebra ℂ rookTwo.Carrier) = 10
  omega

end RookMonoidAlgebras.R004359