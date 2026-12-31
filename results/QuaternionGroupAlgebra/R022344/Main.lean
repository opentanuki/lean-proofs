import Catalogue.QuaternionGroupAlgebra
import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Standard.MonoidAlgebraBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.StructuredMatMul
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import OpenTanuki.Algebra.QuadraticGroupAlgebra

/-! Over an algebraically closed field `R` in which `2` is invertible, the group algebra of the
quaternion group `Q_8` has tensor rank `11`. The Alder-Strassen bound `2|G| - k(G)` with the five
conjugacy classes of `Q_8` gives at least `11`. For the upper bound, with `ι² = -1` in `R`, the four
characters of `Q_8` and Strassen's seven products on its two-dimensional representation give
eleven products. -/

namespace QuaternionGroupAlgebra.R022344
open OpenTanuki Catalogue SparseDecomposition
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


/-- An integer tensor whose `D`-fold multiple has a verified sparse decomposition over the Gaussian
integers has rank at most the number of terms over every commutative ring that receives the
Gaussian integers and in which `D` is a unit. -/
theorem tensorRank_le_of_check_gauss {m n k : ℕ} (T : Tensor m n k ℤ) (D : ℤ)
    (terms : List (Term m n k GaussianInt))
    (h : check terms (StructuredMatMul.denseSlices fun i j o => ((D * T i j o : ℤ) : GaussianInt)) = true)
    (S : Type*) [CommRing S] (φ : GaussianInt →+* S) (hD : IsUnit (D : S)) :
    tensorRank (fun i j o => (T i j o : S)) ≤ terms.length := by
  have d := ((ofCheck terms _ h).map φ).smul (hD.unit⁻¹ : Sˣ).val
  rw [StructuredMatMul.toTensor_denseSlices] at d
  have hT : ((hD.unit⁻¹ : Sˣ).val • fun i j o => φ (((D * T i j o : ℤ) : GaussianInt))) =
      fun i j o => (T i j o : S) := by
    funext i j o
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, map_mul, map_intCast]
    rw [← mul_assoc, show ((hD.unit⁻¹ : Sˣ) : S) * (D : S) = 1 from hD.val_inv_mul, one_mul]
  exact tensorRank_le (hT ▸ d)

/-- The group algebra tensor of `Q_8` in the basis `1, i, j, k, -1, -i, -j, -k`. -/
def Tz : Tensor 8 8 8 ℤ := fun i j o =>
  if QuaternionGroupAlgebra.element i * QuaternionGroupAlgebra.element j =
    QuaternionGroupAlgebra.element o then 1 else 0

/-- Eleven products over `ℤ[i]` for `8` times the group algebra tensor of `Q_8`: the four characters
and Strassen's algorithm on the two-dimensional representation. -/
def terms : List (Term 8 8 8 GaussianInt) := [
  ⟨[(0, ⟨1, 0⟩), (1, ⟨1, 0⟩), (2, ⟨1, 0⟩), (3, ⟨1, 0⟩), (4, ⟨1, 0⟩), (5, ⟨1, 0⟩), (6, ⟨1, 0⟩), (7, ⟨1, 0⟩)], [(0, ⟨1, 0⟩), (1, ⟨1, 0⟩), (2, ⟨1, 0⟩), (3, ⟨1, 0⟩), (4, ⟨1, 0⟩), (5, ⟨1, 0⟩), (6, ⟨1, 0⟩), (7, ⟨1, 0⟩)], [(0, ⟨1, 0⟩), (1, ⟨1, 0⟩), (2, ⟨1, 0⟩), (3, ⟨1, 0⟩), (4, ⟨1, 0⟩), (5, ⟨1, 0⟩), (6, ⟨1, 0⟩), (7, ⟨1, 0⟩)]⟩,
  ⟨[(0, ⟨1, 0⟩), (1, ⟨1, 0⟩), (2, ⟨-1, 0⟩), (3, ⟨-1, 0⟩), (4, ⟨1, 0⟩), (5, ⟨1, 0⟩), (6, ⟨-1, 0⟩), (7, ⟨-1, 0⟩)], [(0, ⟨1, 0⟩), (1, ⟨1, 0⟩), (2, ⟨-1, 0⟩), (3, ⟨-1, 0⟩), (4, ⟨1, 0⟩), (5, ⟨1, 0⟩), (6, ⟨-1, 0⟩), (7, ⟨-1, 0⟩)], [(0, ⟨1, 0⟩), (1, ⟨1, 0⟩), (2, ⟨-1, 0⟩), (3, ⟨-1, 0⟩), (4, ⟨1, 0⟩), (5, ⟨1, 0⟩), (6, ⟨-1, 0⟩), (7, ⟨-1, 0⟩)]⟩,
  ⟨[(0, ⟨1, 0⟩), (1, ⟨-1, 0⟩), (2, ⟨1, 0⟩), (3, ⟨-1, 0⟩), (4, ⟨1, 0⟩), (5, ⟨-1, 0⟩), (6, ⟨1, 0⟩), (7, ⟨-1, 0⟩)], [(0, ⟨1, 0⟩), (1, ⟨-1, 0⟩), (2, ⟨1, 0⟩), (3, ⟨-1, 0⟩), (4, ⟨1, 0⟩), (5, ⟨-1, 0⟩), (6, ⟨1, 0⟩), (7, ⟨-1, 0⟩)], [(0, ⟨1, 0⟩), (1, ⟨-1, 0⟩), (2, ⟨1, 0⟩), (3, ⟨-1, 0⟩), (4, ⟨1, 0⟩), (5, ⟨-1, 0⟩), (6, ⟨1, 0⟩), (7, ⟨-1, 0⟩)]⟩,
  ⟨[(0, ⟨1, 0⟩), (1, ⟨-1, 0⟩), (2, ⟨-1, 0⟩), (3, ⟨1, 0⟩), (4, ⟨1, 0⟩), (5, ⟨-1, 0⟩), (6, ⟨-1, 0⟩), (7, ⟨1, 0⟩)], [(0, ⟨1, 0⟩), (1, ⟨-1, 0⟩), (2, ⟨-1, 0⟩), (3, ⟨1, 0⟩), (4, ⟨1, 0⟩), (5, ⟨-1, 0⟩), (6, ⟨-1, 0⟩), (7, ⟨1, 0⟩)], [(0, ⟨1, 0⟩), (1, ⟨-1, 0⟩), (2, ⟨-1, 0⟩), (3, ⟨1, 0⟩), (4, ⟨1, 0⟩), (5, ⟨-1, 0⟩), (6, ⟨-1, 0⟩), (7, ⟨1, 0⟩)]⟩,
  ⟨[(0, ⟨2, 0⟩), (4, ⟨-2, 0⟩)], [(0, ⟨2, 0⟩), (4, ⟨-2, 0⟩)], [(0, ⟨4, 0⟩), (4, ⟨-4, 0⟩)]⟩,
  ⟨[(0, ⟨1, 0⟩), (1, ⟨0, -1⟩), (2, ⟨1, 0⟩), (3, ⟨0, -1⟩), (4, ⟨-1, 0⟩), (5, ⟨0, 1⟩), (6, ⟨-1, 0⟩), (7, ⟨0, 1⟩)], [(0, ⟨1, 0⟩), (1, ⟨0, 1⟩), (4, ⟨-1, 0⟩), (5, ⟨0, -1⟩)], [(0, ⟨-2, 0⟩), (1, ⟨0, -2⟩), (2, ⟨2, 0⟩), (3, ⟨0, 2⟩), (4, ⟨2, 0⟩), (5, ⟨0, 2⟩), (6, ⟨-2, 0⟩), (7, ⟨0, -2⟩)]⟩,
  ⟨[(0, ⟨1, 0⟩), (1, ⟨0, 1⟩), (4, ⟨-1, 0⟩), (5, ⟨0, -1⟩)], [(0, ⟨-1, 0⟩), (1, ⟨0, 1⟩), (2, ⟨-1, 0⟩), (3, ⟨0, -1⟩), (4, ⟨1, 0⟩), (5, ⟨0, -1⟩), (6, ⟨1, 0⟩), (7, ⟨0, 1⟩)], [(0, ⟨2, 0⟩), (1, ⟨0, 2⟩), (2, ⟨-2, 0⟩), (3, ⟨0, 2⟩), (4, ⟨-2, 0⟩), (5, ⟨0, -2⟩), (6, ⟨2, 0⟩), (7, ⟨0, -2⟩)]⟩,
  ⟨[(0, ⟨1, 0⟩), (1, ⟨0, -1⟩), (4, ⟨-1, 0⟩), (5, ⟨0, 1⟩)], [(0, ⟨-1, 0⟩), (1, ⟨0, -1⟩), (2, ⟨1, 0⟩), (3, ⟨0, -1⟩), (4, ⟨1, 0⟩), (5, ⟨0, 1⟩), (6, ⟨-1, 0⟩), (7, ⟨0, 1⟩)], [(0, ⟨2, 0⟩), (1, ⟨0, -2⟩), (2, ⟨2, 0⟩), (3, ⟨0, 2⟩), (4, ⟨-2, 0⟩), (5, ⟨0, 2⟩), (6, ⟨-2, 0⟩), (7, ⟨0, -2⟩)]⟩,
  ⟨[(0, ⟨1, 0⟩), (1, ⟨0, 1⟩), (2, ⟨-1, 0⟩), (3, ⟨0, -1⟩), (4, ⟨-1, 0⟩), (5, ⟨0, -1⟩), (6, ⟨1, 0⟩), (7, ⟨0, 1⟩)], [(0, ⟨1, 0⟩), (1, ⟨0, -1⟩), (4, ⟨-1, 0⟩), (5, ⟨0, 1⟩)], [(0, ⟨-2, 0⟩), (1, ⟨0, 2⟩), (2, ⟨-2, 0⟩), (3, ⟨0, 2⟩), (4, ⟨2, 0⟩), (5, ⟨0, -2⟩), (6, ⟨2, 0⟩), (7, ⟨0, -2⟩)]⟩,
  ⟨[(0, ⟨-1, 0⟩), (1, ⟨0, -1⟩), (2, ⟨1, 0⟩), (3, ⟨0, -1⟩), (4, ⟨1, 0⟩), (5, ⟨0, 1⟩), (6, ⟨-1, 0⟩), (7, ⟨0, 1⟩)], [(0, ⟨1, 0⟩), (1, ⟨0, 1⟩), (2, ⟨-1, 0⟩), (3, ⟨0, -1⟩), (4, ⟨-1, 0⟩), (5, ⟨0, -1⟩), (6, ⟨1, 0⟩), (7, ⟨0, 1⟩)], [(0, ⟨2, 0⟩), (1, ⟨0, 2⟩), (4, ⟨-2, 0⟩), (5, ⟨0, -2⟩)]⟩,
  ⟨[(0, ⟨-1, 0⟩), (1, ⟨0, 1⟩), (2, ⟨-1, 0⟩), (3, ⟨0, -1⟩), (4, ⟨1, 0⟩), (5, ⟨0, -1⟩), (6, ⟨1, 0⟩), (7, ⟨0, 1⟩)], [(0, ⟨1, 0⟩), (1, ⟨0, -1⟩), (2, ⟨1, 0⟩), (3, ⟨0, -1⟩), (4, ⟨-1, 0⟩), (5, ⟨0, 1⟩), (6, ⟨-1, 0⟩), (7, ⟨0, 1⟩)], [(0, ⟨2, 0⟩), (1, ⟨0, -2⟩), (4, ⟨-2, 0⟩), (5, ⟨0, 2⟩)]⟩
]

/-- `8` times the integer tensor, listed slice by slice. -/
def target : Fin 8 → Slice 8 8 GaussianInt :=
  StructuredMatMul.denseSlices fun i j o => ((8 * Tz i j o : ℤ) : GaussianInt)

theorem slice0 : checkSlice terms 0 (target 0) = true := by
  decide +kernel

theorem slice1 : checkSlice terms 1 (target 1) = true := by
  decide +kernel

theorem slice2 : checkSlice terms 2 (target 2) = true := by
  decide +kernel

theorem slice3 : checkSlice terms 3 (target 3) = true := by
  decide +kernel

theorem slice4 : checkSlice terms 4 (target 4) = true := by
  decide +kernel

theorem slice5 : checkSlice terms 5 (target 5) = true := by
  decide +kernel

theorem slice6 : checkSlice terms 6 (target 6) = true := by
  decide +kernel

theorem slice7 : checkSlice terms 7 (target 7) = true := by
  decide +kernel

theorem checked : check terms target = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5
  · exact slice6
  · exact slice7

theorem length_terms : terms.length = 11 := by
  decide +kernel

/-- Over an algebraically closed field in which `2` is invertible, the group algebra of `Q_8` has
rank at most `11`. -/
theorem upper (R : Type) [Field R] [IsAlgClosed R] [Invertible (2 : R)] :
    algebraRank R (QuaternionGroupAlgebra R) ≤ 11 := by
  obtain ⟨ι, hι⟩ := IsAlgClosed.isSquare (-1 : R)
  let φ : GaussianInt →+* R := Zsqrtd.lift ⟨ι, by rw [← hι]; simp⟩
  have h := tensorRank_le_of_check_gauss Tz 8 terms checked R φ (by
    rw [show ((8 : ℤ) : R) = 2 ^ 3 by norm_num]
    exact (isUnit_of_invertible (2 : R)).pow 3)
  rw [length_terms] at h
  rw [algebraRank_eq (QuaternionGroupAlgebra.basis R)]
  have e : structureTensor (QuaternionGroupAlgebra.basis R) = fun i j o => (Tz i j o : R) := by
    rw [QuaternionGroupAlgebra.basis, structureTensor_monoidAlgebra]
    funext i j o
    simp only [Tensor.groupAlgebra, Tensor.twistedGroup, Tz, QuaternionGroupAlgebra.order_symm_apply]
    split_ifs with hh <;> simp [hh]
  rw [e]
  exact h

theorem rank_main (R : Type) [Field R] [IsAlgClosed R] [Invertible (2 : R)] :
    OpenTanuki.bilinearRank (Catalogue.quaternionGroupAlgebraMultiplication R) = 11 := by
  have h := two_mul_card_sub_le_algebraRank R (QuaternionGroup 2)
  have hc := card_conjClasses_le_of_reps (G := QuaternionGroup 2)
    ![QuaternionGroup.a 0, QuaternionGroup.a 2, QuaternionGroup.a 1, QuaternionGroup.xa 0,
      QuaternionGroup.xa 1] (by decide)
  have hG : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hu := upper R
  show algebraRank R (MonoidAlgebra R (QuaternionGroup 2)) = 11
  change algebraRank R (MonoidAlgebra R (QuaternionGroup 2)) ≤ 11 at hu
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

theorem main (R : Type) [Field R] [IsAlgClosed R] [Invertible (2 : R)] :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.quaternionGroupAlgebraMultiplication R)) = 11 := by

  have hc := card_conjClasses_le_of_reps (G := QuaternionGroup 2)
    ![QuaternionGroup.a 0, QuaternionGroup.a 2, QuaternionGroup.a 1, QuaternionGroup.xa 0,
      QuaternionGroup.xa 1] (by decide)
  have hG : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  exact quad_exact_of_rank (QuaternionGroup 2) R 5 11 hc (by omega) (rank_main R).le

end QuaternionGroupAlgebra.R022344