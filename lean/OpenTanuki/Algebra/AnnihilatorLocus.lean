import OpenTanuki.Algebra.GenericPairSpan
import OpenTanuki.Algebra.CoordinateDerivations
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-! # Annihilators of spans of matrices: kernels, generic points and an incidence bound

Let `K ⊆ Ω` be fields, and let `F` be an intermediate field. This module collects three tools
for counting transcendence degrees of points on linear and bilinear loci, and combines them into
an incidence bound for spans of rank-one matrices.

Kernels over a subfield. Let `A` be a matrix over `Ω` with entries in `F`, and let `ρ` be its
rank. A nonzero `ρ × ρ` minor of `A` singles out `ρ` pivot columns. The kernel of `A` is the
graph of a linear map, with coefficients in `F`, from the other coordinates to the pivot
coordinates (`exists_kernel_param`). Hence every vector `u` with `A u = 0` has coordinates of
transcendence degree at most `|ν| - ρ` over `F`, where `ν` indexes the columns
(`trdeg_adjoin_le_of_mulVec_eq_zero`). Conversely, if `Ω` contains at least `|ν| - ρ` elements
algebraically independent over `F`, some kernel vector attains this bound
(`exists_mulVec_eq_zero_le_trdeg`).

Copies in independent position. Let `E → L → Ω` be fields with `Ω` algebraically closed, and let
`z_t ∈ Ω` be algebraically independent over `L`. Let `g` be a family in `Ω` whose field `E(g)` has
transcendence degree `d` over `E`, at most the number of the `z_t`. Choose a transcendence basis of
`E(g)` over `E`, send it to some of the `z_t`, and extend this embedding to all of `E(g)`, which is
algebraic over the basis. The image of `g` then satisfies every polynomial equation over `E` that
`g` satisfies, and generates a field of transcendence degree at least `d` over `L`
(`exists_algHom_trdeg_le`). In the language of varieties, the dimension of a variety over `E` does
not drop when the base field grows to `L`.

The incidence bound. Let `E` be an intermediate field, let `C_k` be `a × b` matrices with entries
in `E`, and let `S` be their span, with `r := dim S` and `c := ab - r`. A matrix `G` annihilates
`S` if `∑ i, ∑ j, G i j * M i j = 0` for every `M ∈ S`; the annihilators form a space of
dimension `c`. Let `D : ℕ → ℕ` and let `q` be a natural number, and suppose that every nonzero
annihilator of rank `s` has entries of transcendence degree at most `D s - q` over `E`. Let `σ` be
a natural number with `D s + σ ≤ q + c + s` for every `s < σ`. For instance, `σ` can be the first
index with `D σ ≥ q + c`, if `D` increases by at least one at each step before `σ`. Then every
pair `v ∈ Ω^a`, `w ∈ Ω^b` with `v wᵀ ∈ S` has coordinates of transcendence degree at most
`a + b - min(c, σ)` over `E`, provided `Ω` contains `ab` elements algebraically independent over
`E(v)` (`trdeg_add_min_le_of_mem_span`).

The proof counts the incidence of `v` with the annihilators that vanish at `v`. The map
`G ↦ vᵀ G` on annihilators has some rank `e`, and `w` satisfies `e` independent linear equations
with coefficients in `E(v)`, so `w` adds at most `b - e`. If `e < min(c, σ)`, a generic
annihilator `G` with `vᵀ G = 0` has `c - e` degrees of freedom over `E(v)`. On the other hand `G`
has at most `min(c, D s - q)` degrees of freedom over `E`, where `s` is its rank, and `v` lies in
the left kernel of `G`, of dimension `a - s`. Comparing the two counts of the transcendence degree
of `(v, G)` over `E` bounds that of `v` by `a - σ + e`.
-/

namespace OpenTanuki

open Matrix Module

universe u v w

section Kernel

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]

/-- The kernel of a matrix is the kernel of the rows of a nonzero maximal minor. Let `A` have rank
`ρ`, and let the `ρ × ρ` submatrix on the rows `r` and the columns `e` be invertible. Then
`A u = 0` exactly when the rows `r` of `A` annihilate `u`. -/
theorem mulVec_eq_zero_iff_of_det_ne_zero {κ ν : Type*} [Fintype κ] [Fintype ν]
    (A : Matrix κ ν Ω) (r : Fin A.rank → κ) (e : Fin A.rank → ν)
    (hdet : (A.submatrix r e).det ≠ 0) (u : ν → Ω) :
    A *ᵥ u = 0 ↔ A.submatrix r id *ᵥ u = 0 := by
  have hrow : ∀ x : ν → Ω, A.submatrix r id *ᵥ x = fun i => (A *ᵥ x) (r i) := fun x => by
    funext i
    simp [Matrix.mulVec, dotProduct]
  constructor
  · intro h
    rw [hrow, h]
    rfl
  · intro h
    have hle : LinearMap.ker A.mulVecLin ≤ LinearMap.ker (A.submatrix r id).mulVecLin := by
      intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
      rw [hrow, hx]
      rfl
    have hrank : (A.submatrix r id).rank = A.rank := by
      refine le_antisymm (rank_submatrix_le A r id) ?_
      have h1 := rank_of_det_ne_zero hdet
      rw [Fintype.card_fin] at h1
      calc A.rank = ((A.submatrix r id).submatrix id e).rank := h1.symm
        _ ≤ _ := rank_submatrix_le _ id e
    have hk1 : A.rank + finrank Ω (LinearMap.ker A.mulVecLin) = finrank Ω (ν → Ω) :=
      LinearMap.finrank_range_add_finrank_ker _
    have hk2 : (A.submatrix r id).rank + finrank Ω (LinearMap.ker (A.submatrix r id).mulVecLin) =
        finrank Ω (ν → Ω) :=
      LinearMap.finrank_range_add_finrank_ker _
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hu : u ∈ LinearMap.ker (A.submatrix r id).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact h
    rw [← heq, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
    exact hu

/-- A parametrization of the kernel of a matrix over a subfield. Let `A` be a matrix over `Ω` with
entries in an intermediate field `F`, and let `ρ` be its rank. Then there are `ρ` distinct pivot
columns `e` and coefficients `B` in `F`, vanishing on the pivot columns, such that `A u = 0`
exactly when every pivot coordinate `u (e i)` equals `∑ j, B i j * u j`. So the kernel is the graph
of a linear map from the coordinates outside the pivot columns, defined over `F`. -/
theorem exists_kernel_param {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]
    (F : IntermediateField K Ω) (A : Matrix κ ν Ω) (hA : ∀ i j, A i j ∈ F) :
    ∃ (e : Fin A.rank → ν) (B : Fin A.rank → ν → Ω), Function.Injective e ∧
      (∀ i j, B i j ∈ F) ∧ (∀ i j, j ∈ Set.range e → B i j = 0) ∧
      ∀ u : ν → Ω, A *ᵥ u = 0 ↔ ∀ i, u (e i) = ∑ j, B i j * u j := by
  classical
  obtain ⟨r, e, hdet⟩ := exists_submatrix_det_ne_zero_of_le_rank A le_rfl
  have he : Function.Injective e := by
    intro i i' hii'
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne (fun k => by simp [Matrix.submatrix_apply, hii']))
  set W := A.submatrix r e with hWdef
  have hWF : ∀ i j, W⁻¹ i j ∈ F := inv_apply_mem_of_forall_mem W (fun _ _ => hA _ _)
  let B : Fin A.rank → ν → Ω := fun i j =>
    if j ∈ Set.range e then 0 else -∑ l, W⁻¹ i l * A (r l) j
  refine ⟨e, B, he, ?_, ?_, ?_⟩
  · intro i j
    simp only [B]
    split_ifs
    · exact zero_mem _
    · exact neg_mem (sum_mem fun l _ => mul_mem (hWF i l) (hA _ _))
  · intro i j hj
    simp only [B, ite_eq_left hj]
  · intro u
    rw [mulVec_eq_zero_iff_of_det_ne_zero A r e hdet u]
    set z : Fin A.rank → Ω := fun l => ∑ j ∈ (Finset.univ.image e)ᶜ, A (r l) j * u j with hz
    have hsplit : A.submatrix r id *ᵥ u = W *ᵥ (u ∘ e) + z := by
      funext l
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Pi.add_apply,
        Function.comp_apply, hWdef, hz]
      rw [← Finset.sum_image (f := fun j => A (r l) j * u j) (fun a _ b _ h => he h),
        Finset.sum_add_sum_compl]
    have hB : ∀ i, ∑ j, B i j * u j = -(W⁻¹ *ᵥ z) i := by
      intro i
      rw [← Finset.sum_add_sum_compl (Finset.univ.image e)]
      have h1 : ∑ j ∈ Finset.univ.image e, B i j * u j = 0 := Finset.sum_eq_zero fun j hj => by
        have : j ∈ Set.range e := by simpa using hj
        simp only [B, ite_eq_left this, zero_mul]
      have h2 : ∑ j ∈ (Finset.univ.image e)ᶜ, B i j * u j =
          ∑ j ∈ (Finset.univ.image e)ᶜ, (-∑ l, W⁻¹ i l * A (r l) j) * u j :=
        Finset.sum_congr rfl fun j hj => by
          have : j ∉ Set.range e := by simpa using hj
          simp only [B, ite_eq_right this]
      rw [h1, h2, zero_add]
      simp only [Matrix.mulVec, dotProduct, hz, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    have hWunit : IsUnit W.det := isUnit_iff_ne_zero.mpr hdet
    constructor
    · intro h i
      rw [hsplit] at h
      have h2 : W *ᵥ (u ∘ e) = -z := eq_neg_of_add_eq_zero_left h
      have : u ∘ e = -(W⁻¹ *ᵥ z) := by
        calc u ∘ e = W⁻¹ *ᵥ (W *ᵥ (u ∘ e)) := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hWunit, Matrix.one_mulVec]
          _ = -(W⁻¹ *ᵥ z) := by rw [h2, Matrix.mulVec_neg]
      rw [hB]
      exact congrFun this i
    · intro h
      rw [hsplit]
      have : u ∘ e = -(W⁻¹ *ᵥ z) := funext fun i => (h i).trans (hB i)
      rw [this, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hWunit,
        Matrix.one_mulVec, neg_add_cancel]

/-- Vectors in the kernel of a matrix over a subfield have bounded transcendence degree. Let `A` be
a matrix over `Ω` with entries in an intermediate field `F` and columns indexed by `ν`. If
`A u = 0`, then the coordinates of `u` generate a field of transcendence degree at most
`|ν| - rank A` over `F`. -/
theorem trdeg_adjoin_le_of_mulVec_eq_zero {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]
    (F : IntermediateField K Ω) (A : Matrix κ ν Ω) (hA : ∀ i j, A i j ∈ F) (u : ν → Ω)
    (hu : A *ᵥ u = 0) :
    Algebra.trdeg F (IntermediateField.adjoin F (Set.range u)) ≤
      (Fintype.card ν - A.rank : ℕ) := by
  classical
  obtain ⟨e, B, he, hBF, hB0, hker⟩ := exists_kernel_param F A hA
  have hu' := (hker u).mp hu
  set T : Set Ω := Set.range fun j : {j // j ∉ Set.range e} => u j with hT
  have hmemF : ∀ c ∈ F, c ∈ IntermediateField.adjoin F T := fun c hc =>
    IntermediateField.algebraMap_mem _ (⟨c, hc⟩ : F)
  have hsub : Set.range u ⊆ IntermediateField.adjoin F T := by
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [hu' i]
      refine sum_mem fun j' _ => ?_
      by_cases hj' : j' ∈ Set.range e
      · rw [hB0 i j' hj', zero_mul]
        exact zero_mem _
      · exact mul_mem (hmemF _ (hBF i j'))
          (IntermediateField.subset_adjoin F T ⟨⟨j', hj'⟩, rfl⟩)
    · exact IntermediateField.subset_adjoin F T ⟨⟨j, hj⟩, rfl⟩
  refine (trdeg_adjoin_le_of_subset_adjoin hsub).trans
    ((trdeg_adjoin_le_cardinalMk T).trans ((cardinalMk_range_le_card _).trans (le_of_eq ?_)))
  rw [Fintype.card_subtype_compl, Set.card_range_of_injective he, Fintype.card_fin]

/-- Generic vectors in the kernel of a matrix over a subfield. Let `A` be a matrix over `Ω` with
entries in an intermediate field `F` and columns indexed by `ν`, and let `z_t ∈ Ω` be at least
`|ν| - rank A` elements that are algebraically independent over `F`. Then some vector `u` with
`A u = 0` has coordinates generating a field of transcendence degree at least `|ν| - rank A` over
`F`. -/
theorem exists_mulVec_eq_zero_le_trdeg {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]
    (F : IntermediateField K Ω) (A : Matrix κ ν Ω) (hA : ∀ i j, A i j ∈ F)
    {ι : Type*} [Fintype ι] (z : ι → Ω) (hz : AlgebraicIndependent F z)
    (hcard : Fintype.card ν - A.rank ≤ Fintype.card ι) :
    ∃ u : ν → Ω, A *ᵥ u = 0 ∧
      ((Fintype.card ν - A.rank : ℕ) : Cardinal) ≤
        Algebra.trdeg F (IntermediateField.adjoin F (Set.range u)) := by
  classical
  obtain ⟨e, B, he, -, hB0, hker⟩ := exists_kernel_param F A hA
  have hFr : Fintype.card {j // j ∉ Set.range e} = Fintype.card ν - A.rank := by
    rw [Fintype.card_subtype_compl, Set.card_range_of_injective he, Fintype.card_fin]
  obtain ⟨emb⟩ : Nonempty ({j // j ∉ Set.range e} ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by rw [hFr]; exact hcard)
  let u₀ : ν → Ω := fun j => if h : j ∈ Set.range e then 0 else z (emb ⟨j, h⟩)
  let u : ν → Ω := fun j => if h : j ∈ Set.range e then ∑ j', B h.choose j' * u₀ j' else u₀ j
  have hsum : ∀ i, ∑ j, B i j * u j = ∑ j, B i j * u₀ j := fun i =>
    Finset.sum_congr rfl fun j _ => by
      by_cases hj : j ∈ Set.range e
      · rw [hB0 i j hj, zero_mul, zero_mul]
      · simp only [u, dite_eq_right hj]
  refine ⟨u, (hker u).mpr fun i => ?_, ?_⟩
  · have h : e i ∈ Set.range e := ⟨i, rfl⟩
    have hc : h.choose = i := he h.choose_spec
    rw [hsum]
    simp only [u, dite_eq_left h, hc]
  · have hind : AlgebraicIndependent F (fun f : {j // j ∉ Set.range e} => z (emb f)) :=
      hz.comp _ emb.injective
    have hmem : ∀ f : {j // j ∉ Set.range e},
        z (emb f) ∈ IntermediateField.adjoin F (Set.range u) := fun f => by
      have : u f.1 = z (emb f) := by simp only [u, u₀, dite_eq_right f.2]
      rw [← this]
      exact IntermediateField.subset_adjoin F _ ⟨f.1, rfl⟩
    have := card_le_trdeg_of_mem hind _ hmem
    rwa [hFr] at this

end Kernel

section Tower

variable {Ω : Type v} [Field Ω]

/-- The tower law for generated fields. For a field `F → Ω` and sets `S` and `T` of elements of
`Ω`, the transcendence degree of `F(S ∪ T)` over `F` is that of `F(S)` over `F` plus that of
`F(S)(T)` over `F(S)`. -/
theorem trdeg_adjoin_union_eq {F : Type*} [Field F] [Algebra F Ω] (S T : Set Ω) :
    Algebra.trdeg F (IntermediateField.adjoin F (S ∪ T)) =
      Algebra.trdeg F (IntermediateField.adjoin F S) +
        Algebra.trdeg (IntermediateField.adjoin F S)
          (IntermediateField.adjoin (IntermediateField.adjoin F S) T) := by
  set E := IntermediateField.adjoin F S
  have : FaithfulSMul F E :=
    (faithfulSMul_iff_algebraMap_injective F E).mpr (algebraMap F E).injective
  have : FaithfulSMul E (IntermediateField.adjoin E T) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap E _).injective
  rw [trdeg_add_eq F E (A := IntermediateField.adjoin E T)]
  exact (IntermediateField.equivOfEq (IntermediateField.adjoin_adjoin_left F S T)).trdeg_eq.symm

/-- The field generated by a finite family has finite transcendence degree. -/
theorem trdeg_adjoin_range_lt_aleph0 {F : Type*} [Field F] [Algebra F Ω] {ι : Type*} [Fintype ι]
    (u : ι → Ω) : Algebra.trdeg F (IntermediateField.adjoin F (Set.range u)) < Cardinal.aleph0 :=
  (trdeg_adjoin_le_cardinalMk _).trans_lt
    ((cardinalMk_range_le_card _).trans_lt Cardinal.natCast_lt_aleph0)

end Tower

section Copy

/-- A copy of a finitely generated extension in independent position. Let `E → L → Ω` be fields
with `Ω` algebraically closed, and let `z_t ∈ Ω` be algebraically independent over `L`. Let `g` be
a family in `Ω` such that the field `E(g)` has transcendence degree over `E` at most the number of
the `z_t`. Then there is an embedding `ψ` of `E(g)` into `Ω` over `E` such that the images of the
`g_k` generate over `L` a field of transcendence degree at least that of `E(g)` over `E`.
Geometrically, every point of a variety over `E` has a conjugate over `E` that is as generic over
`L` as the point is over `E`; so the dimension of a variety over `E` does not drop over `L`. -/
theorem exists_algHom_trdeg_le {E : Type u} {L : Type v} {Ω : Type w} [Field E] [Field L]
    [Field Ω] [Algebra E L] [Algebra L Ω] [Algebra E Ω] [IsScalarTower E L Ω] [IsAlgClosed Ω]
    {ι : Type*} [Fintype ι] (z : ι → Ω) (hz : AlgebraicIndependent L z)
    {κ : Type*} (g : κ → Ω)
    (hcard : Algebra.trdeg E (IntermediateField.adjoin E (Set.range g)) ≤ Fintype.card ι) :
    ∃ ψ : IntermediateField.adjoin E (Set.range g) →ₐ[E] Ω,
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range g)) ≤
        Algebra.trdeg L (IntermediateField.adjoin L
          (Set.range fun k => ψ ⟨g k, IntermediateField.subset_adjoin E _ ⟨k, rfl⟩⟩)) := by
  classical
  set F := IntermediateField.adjoin E (Set.range g)
  have : FaithfulSMul E F :=
    (faithfulSMul_iff_algebraMap_injective E F).mpr (algebraMap E F).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E F
  have hsF : Cardinal.mk s = Algebra.trdeg E F := hs.cardinalMk_eq_trdeg
  have hsfin : Cardinal.mk s < Cardinal.aleph0 :=
    hsF ▸ hcard.trans_lt (Cardinal.natCast_lt_aleph0)
  have : Finite s := Cardinal.lt_aleph0_iff_finite.mp hsfin
  have : Fintype s := Fintype.ofFinite s
  have hscard : Fintype.card s ≤ Fintype.card ι := by
    have h := hsF ▸ hcard
    rw [Cardinal.mk_fintype] at h
    exact_mod_cast h
  obtain ⟨emb⟩ : Nonempty (s ↪ ι) := Function.Embedding.nonempty_of_card_le hscard
  have hzE : AlgebraicIndependent E (z ∘ emb) :=
    (hz.restrictScalars (algebraMap E L).injective).comp emb emb.injective
  let φ₁ : FractionRing (MvPolynomial s E) →ₐ[E] Ω :=
    IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp hzE)
  let Fs := IntermediateField.adjoin E (Set.range ((↑) : s → F))
  let φ₂ : Fs →ₐ[E] Ω := φ₁.comp hs.1.aevalEquivField.symm.toAlgHom
  have : Algebra.IsAlgebraic Fs F := hs.isAlgebraic_field
  obtain ⟨ψ, hψ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := E) (L := Fs) (E := F)
    (M := Ω) φ₂
  refine ⟨ψ, ?_⟩
  have hψs : ∀ i : s, ψ (i : F) = z (emb i) := by
    intro i
    have hi : (i : F) ∈ Fs := IntermediateField.subset_adjoin E _ ⟨i, rfl⟩
    have h2 : ψ (algebraMap Fs F ⟨(i : F), hi⟩) = φ₂ ⟨(i : F), hi⟩ := by
      rw [← hψ]
      rfl
    have h1 : algebraMap Fs F ⟨(i : F), hi⟩ = (i : F) := rfl
    rw [h1] at h2
    rw [h2]
    have h3 : hs.1.aevalEquivField.symm ⟨(i : F), hi⟩ =
        algebraMap (MvPolynomial s E) _ (MvPolynomial.X i) := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
    change φ₁ (hs.1.aevalEquivField.symm ⟨(i : F), hi⟩) = z (emb i)
    rw [h3]
    simp only [φ₁, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X (z ∘ emb) i
  set T := IntermediateField.adjoin L
    (Set.range fun k => ψ ⟨g k, IntermediateField.subset_adjoin E _ ⟨k, rfl⟩⟩) with hT
  have hψT : ∀ f : F, ψ f ∈ T := by
    rintro ⟨f, hf⟩
    induction hf using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact IntermediateField.subset_adjoin L _ ⟨k, rfl⟩
    | algebraMap x =>
      have : (⟨algebraMap E Ω x, IntermediateField.algebraMap_mem _ x⟩ : F) = algebraMap E F x :=
        rfl
      rw [this, AlgHom.commutes, IsScalarTower.algebraMap_apply E L Ω]
      exact IntermediateField.algebraMap_mem T _
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, add_mem hx hy⟩ : F) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add]
      exact add_mem ihx ihy
    | inv x hx ih =>
      have : (⟨x⁻¹, inv_mem hx⟩ : F) = (⟨x, hx⟩ : F)⁻¹ := rfl
      rw [this, map_inv₀]
      exact inv_mem ih
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, mul_mem hx hy⟩ : F) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, map_mul]
      exact mul_mem ihx ihy
  have hind : AlgebraicIndependent L (fun i : s => z (emb i)) := hz.comp emb emb.injective
  have := card_le_trdeg_of_mem hind T (fun i => (hψs i) ▸ hψT i)
  rw [← hsF, Cardinal.mk_fintype]
  exact this

end Copy

section Locus

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]

/-- The rank of a flattened family of matrices. Let `C_k` be `a × b` matrices, and let `C` be the
matrix whose row `k` lists the entries of `C_k`. Then the rank of `C` is the dimension of the span
of the `C_k`. -/
theorem rank_flatten_eq_finrank_span {κ : Type*} [Fintype κ] {a b : ℕ}
    (C : κ → Matrix (Fin a) (Fin b) Ω) :
    (Matrix.of fun k (p : Fin a × Fin b) => C k p.1 p.2).rank =
      finrank Ω (Submodule.span Ω (Set.range C)) := by
  rw [Matrix.rank_eq_finrank_span_row]
  let e := (LinearEquiv.curry Ω Ω (Fin a) (Fin b)).trans (Matrix.ofLinearEquiv Ω)
  have hC : (fun k => e ((Matrix.of fun k (p : Fin a × Fin b) => C k p.1 p.2).row k)) = C := by
    funext k
    ext i j
    rfl
  rw [← LinearEquiv.finrank_map_eq e, Submodule.map_span, ← Set.range_comp]
  exact congrArg (fun S : Set (Matrix (Fin a) (Fin b) Ω) => finrank Ω (Submodule.span Ω S))
    (congrArg Set.range hC)

/-- A bilinear pairing that vanishes on a spanning family vanishes on the span. Let `G` and the
`C_k` be `a × b` matrices with `∑ i, ∑ j, G i j * C_k i j = 0` for every `k`. Then the same sum
vanishes for every matrix `M` in the span of the `C_k`. -/
theorem sum_mul_eq_zero_of_mem_span {κ : Type*} {a b : ℕ} (C : κ → Matrix (Fin a) (Fin b) Ω)
    (G : Matrix (Fin a) (Fin b) Ω) (hG : ∀ k, ∑ i, ∑ j, G i j * C k i j = 0)
    {M : Matrix (Fin a) (Fin b) Ω} (hM : M ∈ Submodule.span Ω (Set.range C)) :
    ∑ i, ∑ j, G i j * M i j = 0 := by
  let ℓ : Matrix (Fin a) (Fin b) Ω →ₗ[Ω] Ω :=
    { toFun := fun M => ∑ i, ∑ j, G i j * M i j
      map_add' := fun M M' => by
        simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
  have hle : Submodule.span Ω (Set.range C) ≤ LinearMap.ker ℓ :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hG k)
  exact hle hM

/-- The incidence codimension bound. Let `E` be an intermediate field of `Ω`, let `C_k` be
`a × b` matrices with entries in `E`, and let `S` be their span, of dimension `r`, with
annihilator dimension `c := ab - r`. Let `v ∈ Ω^a` and `w ∈ Ω^b` satisfy `v wᵀ ∈ S`. Let
`D : ℕ → ℕ`, and let `q` and `σ` be natural numbers such that `D s + σ ≤ q + c + s` for every
`s < σ`. Suppose that every nonzero `a × b` matrix `G` with `∑ i, ∑ j, G i j * C_k i j = 0` for
all `k` has entries of transcendence degree at most `D (rank G) - q` over `E`, in the form
`trdeg + q ≤ D (rank G)`. Suppose also that `Ω` contains `ab` elements algebraically independent
over `E(v)`. Then the coordinates of `v` and `w` generate a field of transcendence degree at most
`a + b - min(c, σ)` over `E`.

For the proof, write `G ↦ (vᵀ G)` for the evaluation of the annihilator at `v`, and let `e` be its
rank. The vector `w` satisfies `e` independent linear equations with coefficients in `E(v)`, so it
contributes at most `b - e`. If `e < min(c, σ)`, take a generic annihilator `G` with `vᵀ G = 0`,
which has `c - e` degrees of freedom over `E(v)`. Its rank `s` and the bound on `G` give at most
`min(c, D s - q)` degrees of freedom to `G`, and `v` lies in the left kernel of `G`, of dimension
`a - s`. Comparing the two counts of the transcendence degree of `(v, G)` bounds that of `v` by
`a - σ + e`. -/
theorem trdeg_add_min_le_of_mem_span (E : IntermediateField K Ω) {κ : Type*} [Fintype κ]
    {a b : ℕ} (C : κ → Matrix (Fin a) (Fin b) Ω) (hC : ∀ k i j, C k i j ∈ E)
    (v : Fin a → Ω) (w : Fin b → Ω) (hvw : vecMulVec v w ∈ Submodule.span Ω (Set.range C))
    (q σ : ℕ) (D : ℕ → ℕ)
    (hD : ∀ s < σ, D s + σ ≤ q + (a * b - finrank Ω (Submodule.span Ω (Set.range C))) + s)
    (hann : ∀ G : Matrix (Fin a) (Fin b) Ω, G ≠ 0 → (∀ k, ∑ i, ∑ j, G i j * C k i j = 0) →
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range fun p : Fin a × Fin b => G p.1 p.2)) +
        q ≤ D G.rank)
    {ι : Type*} [Fintype ι] (z : ι → Ω)
    (hz : AlgebraicIndependent (IntermediateField.adjoin E (Set.range v)) z)
    (hcard : a * b ≤ Fintype.card ι) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range (Sum.elim v w))) +
      min (a * b - finrank Ω (Submodule.span Ω (Set.range C))) σ ≤ (a + b : ℕ) := by
  classical
  set Cm : Matrix κ (Fin a × Fin b) Ω := Matrix.of fun k p => C k p.1 p.2 with hCm
  rw [← rank_flatten_eq_finrank_span C] at hD ⊢
  set c := a * b - Cm.rank with hc
  obtain ⟨e, B, he, hBE, hB0, hker⟩ := exists_kernel_param E Cm (fun k p => hC k p.1 p.2)
  have hFr : Fintype.card {p : Fin a × Fin b // p ∉ Set.range e} = c := by
    rw [Fintype.card_subtype_compl, Set.card_range_of_injective he, Fintype.card_fin,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  -- The vectors `g f` of the kernel with one free coordinate `f` equal to one.
  let g : {p : Fin a × Fin b // p ∉ Set.range e} → (Fin a × Fin b) → Ω := fun f p =>
    if h : p ∈ Set.range e then B h.choose f.1 else if p = f.1 then 1 else 0
  have hgfree : ∀ (f : {p : Fin a × Fin b // p ∉ Set.range e}) (p : Fin a × Fin b),
      p ∉ Set.range e → g f p = if p = f.1 then 1 else 0 := fun f p hp => by
    simp only [g, dite_eq_right hp]
  have hgE : ∀ f p, g f p ∈ E := fun f p => by
    simp only [g]
    split_ifs
    · exact hBE _ _
    · exact one_mem _
    · exact zero_mem _
  have hBg : ∀ i (f : {p : Fin a × Fin b // p ∉ Set.range e}), ∑ p, B i p * g f p = B i f.1 := by
    intro i f
    rw [Finset.sum_eq_single f.1]
    · rw [hgfree f f.1 f.2, ite_eq_left rfl, mul_one]
    · intro p _ hp
      by_cases hpe : p ∈ Set.range e
      · rw [hB0 i p hpe, zero_mul]
      · rw [hgfree f p hpe, ite_eq_right hp, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hgker : ∀ f, Cm *ᵥ g f = 0 := fun f => (hker (g f)).mpr fun i => by
    rw [hBg]
    have h : e i ∈ Set.range e := ⟨i, rfl⟩
    have hc : h.choose = i := he h.choose_spec
    simp only [g, dite_eq_left h, hc]
  -- The pairing of `C_k` with a kernel vector.
  have hpair : ∀ G : (Fin a × Fin b) → Ω, Cm *ᵥ G = 0 →
      ∀ k, ∑ i, ∑ j, G (i, j) * C k i j = 0 := fun G hG k => by
    have := congrFun hG k
    simp only [Matrix.mulVec, dotProduct, hCm, Matrix.of_apply, Pi.zero_apply,
      Fintype.sum_prod_type] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- The equations for `w`.
  set Ev := IntermediateField.adjoin E (Set.range v) with hEv
  let R : Matrix {p : Fin a × Fin b // p ∉ Set.range e} (Fin b) Ω :=
    Matrix.of fun f j => ∑ i, v i * g f (i, j)
  have hEEv : ∀ x ∈ E, x ∈ Ev := fun x hx => IntermediateField.algebraMap_mem Ev (⟨x, hx⟩ : E)
  have hREv : ∀ f j, R f j ∈ Ev := fun f j => by
    simp only [R, Matrix.of_apply]
    exact sum_mem fun i _ =>
      mul_mem (IntermediateField.subset_adjoin E (Set.range v) ⟨i, rfl⟩) (hEEv _ (hgE f (i, j)))
  have hRw : R *ᵥ w = 0 := by
    funext f
    have := sum_mul_eq_zero_of_mem_span C (Matrix.of fun i j => g f (i, j))
      (hpair (g f) (hgker f)) hvw
    simp only [Matrix.mulVec, dotProduct, R, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    simp only [vecMulVec_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have he'c : R.rank ≤ c := hFr ▸ R.rank_le_card_height
  have he'b : R.rank ≤ b := (R.rank_le_card_width).trans (by simp)
  have hw := trdeg_adjoin_le_of_mulVec_eq_zero Ev R hREv w hRw
  rw [Fintype.card_fin] at hw
  rw [Set.Sum.elim_range, trdeg_adjoin_union_eq (F := E) (Set.range v) (Set.range w)]
  obtain ⟨tv, htv⟩ := Cardinal.lt_aleph0.mp (trdeg_adjoin_range_lt_aleph0 (F := E) v)
  obtain ⟨tw, htw⟩ := Cardinal.lt_aleph0.mp (trdeg_adjoin_range_lt_aleph0 (F := Ev) w)
  have htva : (tv : Cardinal) ≤ (a : ℕ) := htv ▸ (trdeg_adjoin_le_cardinalMk _).trans
    ((cardinalMk_range_le_card v).trans (by simp))
  rw [← hEv, htv, htw]
  rw [htw] at hw
  norm_cast at hw htva ⊢
  by_cases hcase : min c σ ≤ R.rank
  · omega
  push Not at hcase
  -- A generic annihilator vanishing at `v`.
  obtain ⟨μ, hμ, hμtr⟩ := exists_mulVec_eq_zero_le_trdeg Ev Rᵀ (fun j f => hREv f j) z hz
    (by rw [hFr]; omega)
  rw [Matrix.rank_transpose, hFr] at hμtr
  set G : (Fin a × Fin b) → Ω := ∑ f, μ f • g f with hGdef
  set Gm : Matrix (Fin a) (Fin b) Ω := Matrix.of fun i j => G (i, j) with hGm
  have hGapply : ∀ p, G p = ∑ f, μ f * g f p := fun p => by
    simp only [hGdef, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hGfree : ∀ f, G f.1 = μ f := fun f => by
    rw [hGapply, Finset.sum_eq_single f]
    · rw [hgfree f f.1 f.2, ite_eq_left rfl, mul_one]
    · intro f' _ hf'
      rw [hgfree f' f.1 f.2, ite_eq_right (fun h => hf' (Subtype.ext h).symm), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hGker : Cm *ᵥ G = 0 := by
    rw [hGdef, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun f _ => by rw [Matrix.mulVec_smul, hgker, smul_zero]
  have hGC : ∀ k, ∑ i, ∑ j, Gm i j * C k i j = 0 := hpair G hGker
  have hGv : Gmᵀ *ᵥ v = 0 := by
    funext j
    have key : (Gmᵀ *ᵥ v) j = (Rᵀ *ᵥ μ) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, hGm, hGapply,
        R, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ => by ring
    rw [key, hμ]
  have hμne : ∃ f, μ f ≠ 0 := by
    by_contra h0
    push Not at h0
    have hzero : Algebra.trdeg Ev (IntermediateField.adjoin Ev (Set.range μ)) ≤ 0 := by
      have hsub : Set.range μ ⊆ IntermediateField.adjoin Ev (∅ : Set Ω) := by
        rintro _ ⟨f, rfl⟩
        rw [h0 f]
        exact zero_mem _
      refine (trdeg_adjoin_le_of_subset_adjoin hsub).trans ?_
      simpa using trdeg_adjoin_le_cardinalMk (K := Ev) (∅ : Set Ω)
    have := hμtr.trans hzero
    norm_cast at this
    omega
  have hGne : Gm ≠ 0 := by
    obtain ⟨f, hf⟩ := hμne
    intro h0
    apply hf
    rw [← hGfree f]
    exact congrFun (congrFun h0 f.1.1) f.1.2
  -- The two counts.
  have hTGc := trdeg_adjoin_le_of_mulVec_eq_zero E Cm (fun k p => hC k p.1 p.2) G hGker
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hTGc
  have hTGD := hann Gm hGne hGC
  have hrange : (Set.range fun p : Fin a × Fin b => Gm p.1 p.2) = Set.range G := rfl
  rw [hrange] at hTGD
  set EG := IntermediateField.adjoin E (Set.range G) with hEG
  have hvG := trdeg_adjoin_le_of_mulVec_eq_zero EG Gmᵀ
    (fun j i => IntermediateField.subset_adjoin E _ ⟨(i, j), rfl⟩) v hGv
  rw [Fintype.card_fin, Matrix.rank_transpose] at hvG
  have h1 := trdeg_adjoin_union_eq (F := E) (Set.range v) (Set.range μ)
  have h2 := trdeg_adjoin_union_eq (F := E) (Set.range G) (Set.range v)
  have h3 : Algebra.trdeg E (IntermediateField.adjoin E (Set.range v ∪ Set.range μ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range G ∪ Set.range v)) := by
    refine trdeg_adjoin_le_of_subset_adjoin ?_
    rintro _ (⟨i, rfl⟩ | ⟨f, rfl⟩)
    · exact IntermediateField.subset_adjoin E _ (Or.inr ⟨i, rfl⟩)
    · rw [← hGfree f]
      exact IntermediateField.subset_adjoin E _ (Or.inl ⟨f.1, rfl⟩)
  obtain ⟨tμ, htμ⟩ := Cardinal.lt_aleph0.mp (trdeg_adjoin_range_lt_aleph0 (F := Ev) μ)
  obtain ⟨tG, htG⟩ := Cardinal.lt_aleph0.mp (trdeg_adjoin_range_lt_aleph0 (F := E) G)
  rw [← hEG] at htG
  obtain ⟨tvG, htvG⟩ := Cardinal.lt_aleph0.mp (trdeg_adjoin_range_lt_aleph0 (F := EG) v)
  rw [← hEv, htv, htμ] at h1
  rw [← hEG] at h2
  rw [htG, htvG] at h2
  rw [h1, h2] at h3
  rw [htμ] at hμtr
  rw [htG] at hTGc hTGD
  rw [htvG] at hvG
  norm_cast at h3 hμtr hTGc hTGD hvG
  have hsa : Gm.rank ≤ a := Gm.rank_le_height
  have hDs := hD Gm.rank
  by_cases hsσ : σ ≤ Gm.rank
  · omega
  · have := hDs (by omega)
    omega

end Locus

end OpenTanuki
