import OpenTanuki.Tensor.AdditivityFour

/-! Additivity of the tensor rank for a summand of rank five. Write `T ⊕ T'` for the direct sum of
two tensors, `R` for the tensor rank, and `ρ₁`, `ρ₂`, `ρ₃` for the ranks of the three flattenings
of `T'`. Additivity is already known when `R(T') ≤ ρᵢ + 1` for some mode `i`. This module proves it
when `R(T') ≤ ρᵢ + 2` holds for two of the three modes, over every field. A summand of rank five
satisfies one of the two conditions, so the rank is additive whenever one summand has rank at most
five, over every field, finite fields included.

The proof fixes a decomposition of `T ⊕ T'` of length `r := R(T ⊕ T')` and supposes
`r < R(T) + R(T')`. Every factor of every term splits into a part in the first block and a part in
the second block. A projection inequality limits how the terms reach across the blocks: let `E` be
the span of the second-block parts of the first factors of those terms whose second factor has a
nonzero first-block part; then `R(T) + dim E + ρ₃ ≤ r`. This is Lemma 3.5 of Buczyński, Postinghel
and Rupniewski in tensor form. Its proof restricts the second mode to the first block. The products
of first and second factors span a space of dimension at most `r` that contains the third-mode
slices of `T'`, and these slices vanish under the restriction, so the restricted products span a
space of dimension at most `r - ρ₃`. A basis of that space, chosen among the restricted products,
gives a decomposition of the restricted tensor. The second-block parts of the first factors of its
terms span `E`, so some set `K` of its terms has second-block first factors forming a basis of `E`.
A substitution in the first mode kills the first factors of the terms in `K`, removes these
`dim E` terms, and leaves `T`.

Under the hypothesis on the second and third modes, four spaces of this kind have dimension at most
one. Two of them, `L₂` and `L₃`, collect the second-block parts of first factors, over the terms
whose second factor, respectively third factor, meets the first block. The other two collect the
second-block parts of second and third factors, over the terms whose first factor meets the first
block. If `L₂` and `L₃` together span a space of dimension two, then they meet only in zero. Every
term whose second and third factors both meet the first block then has its first factor inside the
first block, and counting the terms that reach each corner block gives `r ≥ R(T) + R(T')`.
Otherwise `L₂` and `L₃` lie on one line, and the terms that lie entirely in the second block are
discarded. The second-block parts of the other terms add up to a tensor `T₁` of the form
`u ⊗ y ⊗ z + x ⊗ N`, and `R(T') ≤ R(T₁) + d` and `R(T ⊕ T₁) ≤ r - d` for the number `d` of discarded
terms. The rank of such a tensor exceeds the rank of its second flattening by at most one, so
`R(T ⊕ T₁) = R(T) + R(T₁)`, and again `r ≥ R(T) + R(T')`.

For a summand `T'` of rank five whose flattenings all have rank at most three, the bound
`R(T') ≤ ρᵢ ρⱼ` for any two modes forces two flattenings of rank three, and `5 ≤ 3 + 2`. The proof
uses neither the digestion lemma (Lemma 4.15 of Buczyński, Postinghel and Rupniewski) nor a
classification of small tensors. -/

namespace OpenTanuki

open Finset Matrix

variable {m n k m' n' k' : ℕ}

section Ring

variable {R : Type*} [CommRing R]

/-- Exchanging the first two modes commutes with the direct sum. -/
theorem Tensor.directSum_swap (T : Tensor m n k R) (T' : Tensor m' n' k' R) :
    (T.directSum T').swap = T.swap.directSum T'.swap := by
  funext j i o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp [Tensor.swap, Tensor.directSum]

end Ring

section Field

variable {F : Type*} [Field F]

/-! Relabeling the modes of flattenings. -/

/-- Exchanging the first two modes keeps the rank of the third flattening. -/
theorem rank_flatThird_swap (T : Tensor m n k F) : T.swap.flatThird.rank = T.flatThird.rank := by
  rw [show T.swap.flatThird = T.flatThird.submatrix (Equiv.refl _) (Equiv.prodComm _ _) from by
    ext o p; rfl, Matrix.rank_submatrix]

/-- After exchanging the first two modes and cycling, the third flattening has the rank of the
second flattening of the original tensor. -/
theorem rank_flatThird_swap_cycle (T : Tensor m n k F) :
    T.swap.cycle.flatThird.rank = T.flatSecond.rank := by
  rw [show T.swap.cycle.flatThird =
      T.flatSecond.submatrix (Equiv.refl _) (Equiv.prodComm _ _) from by ext o p; rfl,
    Matrix.rank_submatrix]

/-! Substitution along a given decomposition. -/

/-- A substitution in the second block of the first mode, along a given decomposition. Let `X` be
a tensor whose first mode is split into a first block of size `m` and a second block of size `m'`,
and let `X` be the sum of the pure tensors `a t ⊗ b t ⊗ c t` over a finite index type `ι`. Let `e`
be the dimension of the span of the second-block parts of the vectors `a t`. Then some linear map
`P` from the first mode onto the first block, equal to the identity on the first block, satisfies
`R(P X) + e ≤ |ι|`. -/
theorem exists_blockSubstitution_of_sum {ι : Type*} [Fintype ι] (X : Tensor (m + m') n k F)
    (a : ι → Vec (m + m') F) (b : ι → Vec n F) (c : ι → Vec k F)
    (hX : X = ∑ t, Tensor.pure (a t) (b t) (c t)) :
    ∃ P : Matrix (Fin m) (Fin (m + m')) F,
      (∀ i i₁, P i (Fin.castAdd m' i₁) = if i = i₁ then 1 else 0) ∧
      tensorRank (Tensor.mapFirst P X) +
        Module.finrank F (Submodule.span F (Set.range fun t i => a t (Fin.natAdd m i))) ≤
          Fintype.card ι := by
  classical
  let α : ι → Vec m' F := fun t i => a t (Fin.natAdd m i)
  obtain ⟨κ, τ, hτ, hsp, hli⟩ := exists_linearIndependent' F α
  have : Finite κ := Finite.of_injective τ hτ
  let _ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = Module.finrank F (Submodule.span F (Set.range α)) := by
    rw [← finrank_span_eq_card hli, hsp]
  -- the quotient by the selected first factors is injective on the first block
  let W := Submodule.span F (Set.range (a ∘ τ))
  let inl : Vec m F →ₗ[F] Vec (m + m') F :=
    { toFun := fun v => Fin.append v 0
      map_add' := fun v w => by
        funext i
        induction i using Fin.addCases <;> simp
      map_smul' := fun c v => by
        funext i
        induction i using Fin.addCases <;> simp }
  have hf : LinearMap.ker (W.mkQ ∘ₗ inl) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
    have hc₂ : ∑ j, c j • (α ∘ τ) j = 0 := by
      funext i
      have := congrFun hc (Fin.natAdd m i)
      simpa [inl, α, Finset.sum_apply] using this
    have hc₀ := Fintype.linearIndependent_iff.mp hli c hc₂
    funext i
    have := congrFun hc (Fin.castAdd m' i)
    simpa [inl, hc₀, Finset.sum_apply] using this.symm
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hf
  let φ := g ∘ₗ W.mkQ
  have hφ : ∀ v, φ (inl v) = v := fun v => LinearMap.congr_fun hg v
  refine ⟨LinearMap.toMatrix' φ, fun i i₁ => ?_, ?_⟩
  · have hsingle : (Pi.single (Fin.castAdd m' i₁) 1 : Vec (m + m') F) = inl (Pi.single i₁ 1) := by
      funext x
      induction x using Fin.addCases with
      | left x => simp [inl, Pi.single_apply]
      | right x =>
        have : Fin.natAdd m x ≠ Fin.castAdd m' i₁ := by
          intro h
          have h' := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at h'
          omega
        simp [inl, this]
    have e₁ : LinearMap.toMatrix' φ i (Fin.castAdd m' i₁) =
        (LinearMap.toMatrix' φ *ᵥ Pi.single (Fin.castAdd m' i₁) 1) i := by
      rw [mulVec_single_one]
      rfl
    rw [e₁, LinearMap.toMatrix'_mulVec, hsingle, hφ, Pi.single_apply]
  · set P := LinearMap.toMatrix' φ
    have hkill : ∀ s, P *ᵥ a (τ s) = 0 := by
      intro s
      rw [LinearMap.toMatrix'_mulVec]
      simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
      have hmem : a (τ s) ∈ W := Submodule.subset_span ⟨s, rfl⟩
      rw [(Submodule.Quotient.mk_eq_zero W).mpr hmem, map_zero]
    set K := univ.image τ
    have hsum : Tensor.mapFirst P X = ∑ t ∈ Kᶜ, Tensor.pure (P *ᵥ a t) (b t) (c t) := by
      rw [hX, Tensor.mapFirst_sum]
      simp only [Tensor.mapFirst_pure]
      rw [← Finset.sum_compl_add_sum K, add_eq_left]
      refine Finset.sum_eq_zero fun t ht => ?_
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ht
      rw [hkill s]
      funext i j o
      simp [Tensor.pure]
    have hr := tensorRank_le_iff.mpr (hasDecomposition_of_finsetSum Kᶜ _ _ _ hsum)
    have hK : K.card = Fintype.card κ := by
      rw [Finset.card_image_of_injective _ hτ, Finset.card_univ]
    rw [Finset.card_compl] at hr
    have hKle : K.card ≤ Fintype.card ι := by simpa using Finset.card_le_univ K
    change tensorRank (Tensor.mapFirst P X) + Module.finrank F (Submodule.span F (Set.range α)) ≤ _
    omega

/-! The projection inequality. -/

/-- The projection inequality, Lemma 3.5 of Buczyński, Postinghel and Rupniewski in tensor form.
Let `X` be the direct sum `T ⊕ T'`, and let `D` be a decomposition of `X` of length `r` with terms
`a t ⊗ b t ⊗ c t`. Let `E` be the span of the second-block parts of the vectors `a t`, taken over
the terms `t` whose vector `b t` has a nonzero first-block part. Then the rank of `T` plus the
dimension of `E` plus the rank of the third flattening of `T'` is at most `r`. -/
theorem tensorRank_add_finrank_add_rank_flatThird_le (T : Tensor m n k F)
    (T' : Tensor m' n' k' F) {X : Tensor (m + m') (n + n') (k + k') F}
    (hX : X = T.directSum T') {r : ℕ} (D : Decomposition X r) :
    tensorRank T + Module.finrank F (Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
        {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})) + T'.flatThird.rank ≤ r := by
  classical
  subst hX
  -- the flattened pairs of first and second factors, and their restriction to the first block
  -- of the second mode
  let v : Fin r → (Fin (m + m') × Fin (n + n') → F) := fun t p => D.a t p.1 * D.b t p.2
  let w : Fin r → (Fin (m + m') × Fin n → F) := fun t p => D.a t p.1 * D.b t (Fin.castAdd n' p.2)
  let pr : (Fin (m + m') × Fin (n + n') → F) →ₗ[F] (Fin (m + m') × Fin n → F) :=
    LinearMap.funLeft F F (fun p : Fin (m + m') × Fin n => (p.1, Fin.castAdd n' p.2))
  set V := Submodule.span F (Set.range v) with hV
  set U := Submodule.span F (Set.range w) with hU
  have hUV : V.map pr = U := by
    rw [hV, Submodule.map_span, ← Set.range_comp]
    rfl
  -- the third-mode slices of the second block lie in `V` and vanish on the first block
  let sl : Fin k' → (Fin (m + m') × Fin (n + n') → F) :=
    fun o p => T.directSum T' p.1 p.2 (Fin.natAdd k o)
  have hslV : ∀ o, sl o ∈ V := by
    intro o
    have e : sl o = ∑ t, D.c t (Fin.natAdd k o) • v t := by
      funext p
      simp only [sl, v, D.coefficients, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hslker : ∀ o, pr (sl o) = 0 := by
    intro o
    funext p
    obtain ⟨i, j⟩ := p
    induction i using Fin.addCases <;> simp [pr, sl, LinearMap.funLeft_apply, Tensor.directSum]
  set S := Submodule.span F (Set.range sl) with hS
  have hSV : S ≤ V := Submodule.span_le.mpr (by rintro _ ⟨o, rfl⟩; exact hslV o)
  have hSker : S ≤ LinearMap.ker pr :=
    Submodule.span_le.mpr (by rintro _ ⟨o, rfl⟩; exact hslker o)
  have hSrank : T'.flatThird.rank ≤ Module.finrank F S := by
    let ρ : (Fin (m + m') × Fin (n + n') → F) →ₗ[F] (Fin m' × Fin n' → F) :=
      LinearMap.funLeft F F (fun q : Fin m' × Fin n' => (Fin.natAdd m q.1, Fin.natAdd n q.2))
    have hrow : Set.range T'.flatThird.row = ρ '' Set.range sl := by
      rw [← Set.range_comp]
      congr 1
      funext o q
      simp [ρ, sl, LinearMap.funLeft_apply, Matrix.row, Tensor.flatThird, Tensor.flatFirst,
        Tensor.cycle]
    rw [Matrix.rank_eq_finrank_span_row, hrow, ← Submodule.map_span]
    exact Submodule.finrank_map_le ρ S
  -- dimension count: `U` and `S` fit in `V`
  have hdim : Module.finrank F U + Module.finrank F S ≤ r := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker (pr.domRestrict V)
    rw [LinearMap.range_domRestrict, hUV] at h₁
    have h₂ : Module.finrank F S ≤ Module.finrank F (LinearMap.ker (pr.domRestrict V)) := by
      rw [← (Submodule.comapSubtypeEquivOfLe hSV).finrank_eq]
      apply Submodule.finrank_mono
      intro x hx
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx
      simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply]
      exact hSker hx
    have h₃ : Module.finrank F V ≤ r := by
      simpa [Set.finrank] using finrank_range_le_card (R := F) v
    omega
  -- a basis of `U` among the vectors `w t`
  obtain ⟨κ, τ, hτ, hsp, hli⟩ := exists_linearIndependent' F w
  have : Finite κ := Finite.of_injective τ hτ
  let _ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = Module.finrank F U := by
    rw [← finrank_span_eq_card hli, hsp]
  have hmem : ∀ t, w t ∈ Submodule.span F (Set.range (w ∘ τ)) := by
    intro t
    rw [hsp]
    exact Submodule.subset_span ⟨t, rfl⟩
  choose coef hcoef using fun t => (Submodule.mem_span_range_iff_exists_fun F).mp (hmem t)
  have hcoef' : ∀ t p, w t p = ∑ s, coef t s * w (τ s) p := by
    intro t p
    have := congrFun (hcoef t) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this
    exact this.symm
  -- the restriction of the direct sum to the first block of the second mode
  set Xb : Tensor (m + m') n (k + k') F := (T.directSum T').reindex id (Fin.castAdd n') id
    with hXb
  have hXbsum : Xb = ∑ s, Tensor.pure (D.a (τ s)) (fun j => D.b (τ s) (Fin.castAdd n' j))
      (fun o => ∑ t, coef t s * D.c t o) := by
    funext p j o
    have h₁ : Xb p j o = ∑ t, w t (p, j) * D.c t o := by
      simp only [hXb, Tensor.reindex, id, D.coefficients, w]
    rw [h₁, Finset.sum_congr rfl fun t _ => by rw [hcoef' t (p, j)]]
    simp only [Finset.sum_mul, Finset.sum_apply, Tensor.pure, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [w]
    ring
  obtain ⟨P, hP, hPr⟩ := exists_blockSubstitution_of_sum Xb _ _ _ hXbsum
  -- the selected first factors span the first factors of the terms that meet the first block
  have hspan : Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
      {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0}) ≤
        Submodule.span F (Set.range fun s i => D.a (τ s) (Fin.natAdd m i)) := by
    rw [Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j, D.b t (Fin.castAdd n' j) ≠ 0 := by
      by_contra! H
      exact ht (funext H)
    have key : (fun i => D.a t (Fin.natAdd m i)) = ∑ s, (coef t s * D.b (τ s) (Fin.castAdd n' j₀) /
        D.b t (Fin.castAdd n' j₀)) • fun i => D.a (τ s) (Fin.natAdd m i) := by
      funext i
      have h := hcoef' t (Fin.natAdd m i, j₀)
      simp only [w] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ s, coef t s * D.b (τ s) (Fin.castAdd n' j₀) / D.b t (Fin.castAdd n' j₀) *
          D.a (τ s) (Fin.natAdd m i)) = (∑ s, coef t s * (D.a (τ s) (Fin.natAdd m i) *
            D.b (τ s) (Fin.castAdd n' j₀))) / D.b t (Fin.castAdd n' j₀) by
          rw [div_eq_mul_inv, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by ring]
      rw [← h, mul_div_assoc, div_self hj₀, mul_one]
    show (fun i => D.a t (Fin.natAdd m i)) ∈ Submodule.span F _
    rw [key]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hfin := Submodule.finrank_mono hspan
  -- `T` is a restriction of `P Xb`
  have hT : (Tensor.mapFirst P Xb).reindex id id (Fin.castAdd k') = T := by
    funext i j o
    simp [Tensor.reindex, Tensor.mapFirst, Fin.sum_univ_add, hP, hXb, Tensor.directSum]
  have hTle := tensorRank_reindex_le (Tensor.mapFirst P Xb) id id (Fin.castAdd k')
  rw [hT] at hTle
  rw [hκ] at hPr
  omega

/-! Counting terms in the two corner blocks. -/

/-- Let `D` be a decomposition of length `r` of `T ⊕ T'` with terms `a t ⊗ b t ⊗ c t`. Suppose
that every term whose vectors `b t` and `c t` both have nonzero first-block parts has a vector
`a t` with zero second-block part. Then the rank of `T` plus the rank of `T'` is at most `r`. -/
theorem tensorRank_add_tensorRank_le_of_decomposition (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    {r : ℕ} (D : Decomposition (T.directSum T') r)
    (h : ∀ t, (fun j => D.b t (Fin.castAdd n' j)) ≠ 0 → (fun o => D.c t (Fin.castAdd k' o)) ≠ 0 →
      (fun i => D.a t (Fin.natAdd m i)) = 0) :
    tensorRank T + tensorRank T' ≤ r := by
  classical
  let p : Fin r → Prop := fun t => (fun j => D.b t (Fin.castAdd n' j)) ≠ 0 ∧
    (fun o => D.c t (Fin.castAdd k' o)) ≠ 0
  have hT : T = ∑ t ∈ univ.filter p, Tensor.pure (fun i => D.a t (Fin.castAdd m' i))
      (fun j => D.b t (Fin.castAdd n' j)) (fun o => D.c t (Fin.castAdd k' o)) := by
    funext i j o
    have e := D.coefficients (Fin.castAdd m' i) (Fin.castAdd n' j) (Fin.castAdd k' o)
    rw [Tensor.directSum_left] at e
    simp only [Finset.sum_apply, Tensor.pure]
    rw [e, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rfl
    · simp only [not_and_or, not_not] at ht
      rcases ht with ht | ht
      · have := congrFun ht j
        simp only [Pi.zero_apply] at this
        simp [this]
      · have := congrFun ht o
        simp only [Pi.zero_apply] at this
        simp [this]
  have hT' : T' = ∑ t ∈ univ.filter (fun t => ¬ p t), Tensor.pure (fun i => D.a t (Fin.natAdd m i))
      (fun j => D.b t (Fin.natAdd n j)) (fun o => D.c t (Fin.natAdd k o)) := by
    funext i j o
    have e := D.coefficients (Fin.natAdd m i) (Fin.natAdd n j) (Fin.natAdd k o)
    rw [Tensor.directSum_right] at e
    simp only [Finset.sum_apply, Tensor.pure]
    rw [e, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : p t
    · have := congrFun (h t ht.1 ht.2) i
      simp only [Pi.zero_apply] at this
      simp [ht, this]
    · simp [ht]
  have h₁ := tensorRank_le_iff.mpr (hasDecomposition_of_finsetSum _ _ _ _ hT)
  have h₂ := tensorRank_le_iff.mpr (hasDecomposition_of_finsetSum _ _ _ _ hT')
  have h₃ := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) p
  simp only [Finset.card_univ, Fintype.card_fin] at h₃
  omega

/-- Discarding the terms of the second block. Let `D` be a decomposition of length `r` of
`T ⊕ T'` with terms `a t ⊗ b t ⊗ c t`, and let `G` be a set of terms that contains every term
whose three vectors have a nonzero first-block part. Write `T₁` for the sum over `G` of the pure
tensors formed by the second-block parts of the three vectors. Then `T ⊕ T₁` has rank at most the
number of members of `G`, and the rank of `T'` is at most the rank of `T₁` plus the number of terms
outside `G`. -/
theorem tensorRank_directSum_sum_le (T : Tensor m n k F) (T' : Tensor m' n' k' F) {r : ℕ}
    (D : Decomposition (T.directSum T') r) (G : Finset (Fin r))
    (hG : ∀ t ∉ G, (fun i => D.a t (Fin.castAdd m' i)) = 0 ∧
      (fun j => D.b t (Fin.castAdd n' j)) = 0 ∧ (fun o => D.c t (Fin.castAdd k' o)) = 0) :
    tensorRank (T.directSum (∑ t ∈ G, Tensor.pure (fun i => D.a t (Fin.natAdd m i))
        (fun j => D.b t (Fin.natAdd n j)) (fun o => D.c t (Fin.natAdd k o)))) ≤ G.card ∧
      tensorRank T' ≤ tensorRank (∑ t ∈ G, Tensor.pure (fun i => D.a t (Fin.natAdd m i))
        (fun j => D.b t (Fin.natAdd n j)) (fun o => D.c t (Fin.natAdd k o))) + Gᶜ.card := by
  classical
  set T₁ := ∑ t ∈ G, Tensor.pure (fun i => D.a t (Fin.natAdd m i))
    (fun j => D.b t (Fin.natAdd n j)) (fun o => D.c t (Fin.natAdd k o)) with hT₁
  constructor
  · have hsum : T.directSum T₁ = ∑ t ∈ G, Tensor.pure (D.a t) (D.b t) (D.c t) := by
      funext i j o
      simp only [Finset.sum_apply, Tensor.pure]
      have hX := D.coefficients i j o
      rw [← Finset.sum_add_sum_compl G] at hX
      induction i using Fin.addCases with
      | left i =>
        have h0 : ∑ t ∈ Gᶜ, D.a t (Fin.castAdd m' i) * D.b t j * D.c t o = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have := congrFun (hG t (Finset.mem_compl.mp ht)).1 i
            simp only [Pi.zero_apply] at this
            simp [this]
        rw [h0, add_zero] at hX
        rw [← hX]
        simp [Tensor.directSum]
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          have h0 : ∑ t ∈ Gᶜ, D.a t (Fin.natAdd m i) * D.b t (Fin.castAdd n' j) * D.c t o = 0 :=
            Finset.sum_eq_zero fun t ht => by
              have := congrFun (hG t (Finset.mem_compl.mp ht)).2.1 j
              simp only [Pi.zero_apply] at this
              simp [this]
          rw [h0, add_zero] at hX
          rw [← hX]
          simp [Tensor.directSum]
        | right j =>
          induction o using Fin.addCases with
          | left o =>
            have h0 : ∑ t ∈ Gᶜ, D.a t (Fin.natAdd m i) * D.b t (Fin.natAdd n j) *
                D.c t (Fin.castAdd k' o) = 0 :=
              Finset.sum_eq_zero fun t ht => by
                have := congrFun (hG t (Finset.mem_compl.mp ht)).2.2 o
                simp only [Pi.zero_apply] at this
                simp [this]
            rw [h0, add_zero] at hX
            rw [← hX]
            simp [Tensor.directSum]
          | right o =>
            simp [Tensor.directSum, hT₁, Finset.sum_apply, Tensor.pure]
    rw [hsum]
    exact tensorRank_le_iff.mpr (hasDecomposition_of_finsetSum _ _ _ _ rfl)
  · have hsplit : T' = T₁ + ∑ t ∈ Gᶜ, Tensor.pure (fun i => D.a t (Fin.natAdd m i))
        (fun j => D.b t (Fin.natAdd n j)) (fun o => D.c t (Fin.natAdd k o)) := by
      funext i j o
      have e := D.coefficients (Fin.natAdd m i) (Fin.natAdd n j) (Fin.natAdd k o)
      rw [Tensor.directSum_right] at e
      rw [e, ← Finset.sum_add_sum_compl G]
      simp [hT₁, Finset.sum_apply, Tensor.pure]
    have h₁ := tensorRank_add_le T₁ (∑ t ∈ Gᶜ, Tensor.pure (fun i => D.a t (Fin.natAdd m i))
        (fun j => D.b t (Fin.natAdd n j)) (fun o => D.c t (Fin.natAdd k o)))
    have h₂ := tensorRank_le_iff.mpr (hasDecomposition_of_finsetSum Gᶜ
      (fun t i => D.a t (Fin.natAdd m i)) (fun t j => D.b t (Fin.natAdd n j))
      (fun t o => D.c t (Fin.natAdd k o)) rfl)
    rw [← hsplit] at h₁
    omega

/-! Tensors whose rank exceeds a flattening rank by at most one. -/

/-- Let `x` be a vector and `M` a matrix. The tensor `x ⊗ M`, with entries `x i * M j o`, has rank
at most the rank of `M`. -/
theorem tensorRank_vec_mul_matrix_le (x : Vec m F) (M : Matrix (Fin n) (Fin k) F) :
    tensorRank (fun i j o => x i * M j o : Tensor m n k F) ≤ M.rank := by
  let Y : Tensor n k 1 F := fun j o _ => M j o
  have hY : Y.flatFirst.rank = M.rank := by
    rw [show Y.flatFirst = M.submatrix (Equiv.refl _) (Equiv.prodUnique (Fin k) (Fin 1)) from by
      ext j p; rfl, Matrix.rank_submatrix]
  obtain ⟨Y'', U, -, hU, -⟩ := exists_compress_first Y hY
  have hM : ∀ j o, M j o = ∑ l, U j l * Y'' l o 0 := by
    intro j o
    have := congrFun (congrFun (congrFun hU j) o) 0
    simpa [Tensor.mapFirst, Y] using this.symm
  refine tensorRank_le
    (Decomposition.ofEq (fun _ => x) (fun l j => U j l) (fun l o => Y'' l o 0) ?_)
  funext i j o
  simp only [Finset.sum_apply, Tensor.pure]
  rw [hM, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- Let `Y` be a tensor and `φ` a vector of coefficients. The combination `∑ i, φ i • Y i` of the
first-mode slices of `Y` is a matrix whose rank is at most the rank of the second flattening of
`Y`. -/
theorem rank_sliceCombination_le_rank_flatSecond (Y : Tensor m n k F) (φ : Vec m F) :
    Matrix.rank (fun j o => ∑ i, φ i * Y i j o : Matrix (Fin n) (Fin k) F) ≤
      Y.flatSecond.rank := by
  classical
  let G : Matrix (Fin k × Fin m) (Fin k) F := fun p o => if p.1 = o then φ p.2 else 0
  have e : (fun j o => ∑ i, φ i * Y i j o : Matrix (Fin n) (Fin k) F) = Y.flatSecond * G := by
    ext j o
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [G, Tensor.flatSecond, Tensor.flatFirst, Tensor.cycle, mul_ite, mul_zero]
    simp [Finset.sum_ite_irrel, mul_comm]
  rw [e]
  exact Matrix.rank_mul_le_left _ _

/-- Let `Y` be the sum of a pure tensor `u ⊗ y ⊗ z` and a tensor `x ⊗ N`, where `N` is a matrix.
Then the rank of `Y` is at most the rank of its second flattening plus one. -/
theorem tensorRank_le_rank_flatSecond_add_one_of_eq (Y : Tensor m n k F) (u x : Vec m F)
    (y : Vec n F) (z : Vec k F) (N : Matrix (Fin n) (Fin k) F)
    (hY : Y = Tensor.pure u y z + fun i j o => x i * N j o) :
    tensorRank Y ≤ Y.flatSecond.rank + 1 := by
  by_cases hx : x = 0
  · have e : Y = Tensor.pure u y z := by
      rw [hY, hx]
      funext i j o
      simp
    rw [e]
    exact (tensorRank_pure_le_one u y z).trans (Nat.le_add_left 1 _)
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra! H
    exact hx (funext H)
  set φ : Vec m F := (x i₀)⁻¹ • Pi.single i₀ 1 with hφdef
  have hφ : dot φ x = 1 := by
    rw [hφdef, dot_smul_left, single_dot, inv_mul_cancel₀ hi₀]
  set M : Matrix (Fin n) (Fin k) F := fun j o => ∑ i, φ i * Y i j o with hMdef
  have hM : ∀ j o, M j o = dot φ u * y j * z o + dot φ x * N j o := by
    intro j o
    simp only [hMdef, hY, Pi.add_apply, Tensor.pure, dot, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hY' : Y = Tensor.pure (u - dot φ u • x) y z + fun i j o => x i * M j o := by
    funext i j o
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, hM, hφ]
    rw [hY]
    simp only [Pi.add_apply, Tensor.pure, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h₁ := tensorRank_add_le (Tensor.pure (u - dot φ u • x) y z) (fun i j o => x i * M j o)
  rw [← hY'] at h₁
  have h₂ := tensorRank_pure_le_one (u - dot φ u • x) y z
  have h₃ := tensorRank_vec_mul_matrix_le x M
  have h₄ : M.rank ≤ Y.flatSecond.rank := rank_sliceCombination_le_rank_flatSecond Y φ
  omega

/-- A sum of pure tensors, each either of the form `u ⊗ y ⊗ z` for fixed `y` and `z` or of the form
`x ⊗ M` for a fixed `x`, is a pure tensor `u ⊗ y ⊗ z` plus a tensor `x ⊗ N`. -/
private theorem exists_sum_eq_pure_add {ι : Type*} (G : Finset ι) (p : ι → Vec m F)
    (q : ι → Vec n F) (s : ι → Vec k F) (x : Vec m F) (y : Vec n F) (z : Vec k F)
    (h : ∀ t ∈ G, ((∃ β : F, q t = β • y) ∧ ∃ γ : F, s t = γ • z) ∨ ∃ c : F, p t = c • x) :
    ∃ (u : Vec m F) (N : Matrix (Fin n) (Fin k) F),
      ∑ t ∈ G, Tensor.pure (p t) (q t) (s t) = Tensor.pure u y z + fun i j o => x i * N j o := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨0, 0, by funext i j o; simp [Tensor.pure]⟩
  | insert t G ht ih =>
    obtain ⟨u, N, hN⟩ := ih fun t' ht' => h t' (Finset.mem_insert_of_mem ht')
    rw [Finset.sum_insert ht, hN]
    rcases h t (Finset.mem_insert_self t G) with ⟨⟨β, hβ⟩, γ, hγ⟩ | ⟨c, hc⟩
    · refine ⟨(β * γ) • p t + u, N, ?_⟩
      funext i j o
      simp only [Pi.add_apply, Tensor.pure, hβ, hγ, Pi.smul_apply, smul_eq_mul]
      ring
    · refine ⟨u, fun j o => c * q t j * s t o + N j o, ?_⟩
      funext i j o
      simp only [Pi.add_apply, Tensor.pure, hc, Pi.smul_apply, smul_eq_mul]
      ring

/-- A subspace of dimension at most one consists of the multiples of one vector. -/
private theorem exists_forall_eq_smul_of_finrank_le_one {S : Submodule F (Vec m F)}
    (h : Module.finrank F S ≤ 1) : ∃ x : Vec m F, ∀ w ∈ S, ∃ c : F, w = c • x := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h
  refine ⟨v, fun w hw => ?_⟩
  obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm

/-! The flattening bound plus two in two modes. -/

/-- Let `T'` be a tensor whose rank is at most the rank of its second flattening plus two, and at
most the rank of its third flattening plus two. Then the rank of `T ⊕ T'` is the rank of `T` plus
the rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flatSecond_flatThird_add_two (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h₂ : tensorRank T' ≤ T'.flatSecond.rank + 2)
    (h₃ : tensorRank T' ≤ T'.flatThird.rank + 2) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  classical
  apply le_antisymm (tensorRank_directSum_le T T')
  by_contra hlt
  push Not at hlt
  obtain ⟨D⟩ := hasDecomposition_tensorRank (T.directSum T')
  set r := tensorRank (T.directSum T') with hr
  set LAB := Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
    {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0}) with hLAB
  set LAC := Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
    {t | (fun o => D.c t (Fin.castAdd k' o)) ≠ 0}) with hLAC
  set LBA := Submodule.span F ((fun t j => D.b t (Fin.natAdd n j)) ''
    {t | (fun i => D.a t (Fin.castAdd m' i)) ≠ 0}) with hLBA
  set LCA := Submodule.span F ((fun t o => D.c t (Fin.natAdd k o)) ''
    {t | (fun i => D.a t (Fin.castAdd m' i)) ≠ 0}) with hLCA
  have kAB : tensorRank T + Module.finrank F LAB + T'.flatThird.rank ≤ r :=
    tensorRank_add_finrank_add_rank_flatThird_le T T' rfl D
  have kBA : tensorRank T + Module.finrank F LBA + T'.flatThird.rank ≤ r := by
    have := tensorRank_add_finrank_add_rank_flatThird_le T.swap T'.swap
      (Tensor.directSum_swap T T') D.swap
    rw [tensorRank_swap, rank_flatThird_swap] at this
    exact this
  have kAC : tensorRank T + Module.finrank F LAC + T'.flatSecond.rank ≤ r := by
    have := tensorRank_add_finrank_add_rank_flatThird_le T.swap.cycle T'.swap.cycle
      (by rw [Tensor.directSum_swap, Tensor.directSum_cycle]) D.swap.cycle
    rw [tensorRank_cycle, tensorRank_swap, rank_flatThird_swap_cycle] at this
    exact this
  have kCA : tensorRank T + Module.finrank F LCA + T'.flatSecond.rank ≤ r := by
    have := tensorRank_add_finrank_add_rank_flatThird_le T.cycle.cycle T'.cycle.cycle
      (by rw [Tensor.directSum_cycle, Tensor.directSum_cycle]) D.cycle.cycle
    rw [tensorRank_cycle, tensorRank_cycle] at this
    exact this
  have eBA : Module.finrank F LBA ≤ 1 := by omega
  have eCA : Module.finrank F LCA ≤ 1 := by omega
  have eAB : Module.finrank F LAB ≤ 1 := by omega
  have eAC : Module.finrank F LAC ≤ 1 := by omega
  by_cases hcase : Module.finrank F ↥(LAB ⊔ LAC) ≤ 1
  · obtain ⟨x, hx⟩ := exists_forall_eq_smul_of_finrank_le_one hcase
    obtain ⟨y, hy⟩ := exists_forall_eq_smul_of_finrank_le_one eBA
    obtain ⟨z, hz⟩ := exists_forall_eq_smul_of_finrank_le_one eCA
    set G := univ.filter fun t => ¬ ((fun i => D.a t (Fin.castAdd m' i)) = 0 ∧
      (fun j => D.b t (Fin.castAdd n' j)) = 0 ∧ (fun o => D.c t (Fin.castAdd k' o)) = 0) with hG
    set T₁ := ∑ t ∈ G, Tensor.pure (fun i => D.a t (Fin.natAdd m i))
      (fun j => D.b t (Fin.natAdd n j)) (fun o => D.c t (Fin.natAdd k o)) with hT₁
    obtain ⟨hd₁, hd₂⟩ := tensorRank_directSum_sum_le T T' D G (fun t ht => by
      simpa [hG] using ht)
    have hd₁' : tensorRank (T.directSum T₁) ≤ G.card := hd₁
    have hd₂' : tensorRank T' ≤ tensorRank T₁ + Gᶜ.card := hd₂
    obtain ⟨u, N, hN⟩ := exists_sum_eq_pure_add G (fun t i => D.a t (Fin.natAdd m i))
      (fun t j => D.b t (Fin.natAdd n j)) (fun t o => D.c t (Fin.natAdd k o)) x y z
      (fun t ht => by
        have ht' := (Finset.mem_filter.mp ht).2
        by_cases ha : (fun i => D.a t (Fin.castAdd m' i)) = 0
        · right
          have hbc : (fun j => D.b t (Fin.castAdd n' j)) ≠ 0 ∨
              (fun o => D.c t (Fin.castAdd k' o)) ≠ 0 := by tauto
          apply hx
          rcases hbc with hb | hc
          · exact Submodule.mem_sup_left (Submodule.subset_span ⟨t, hb, rfl⟩)
          · exact Submodule.mem_sup_right (Submodule.subset_span ⟨t, hc, rfl⟩)
        · left
          exact ⟨hy _ (Submodule.subset_span ⟨t, ha, rfl⟩),
            hz _ (Submodule.subset_span ⟨t, ha, rfl⟩)⟩)
    have hN' : T₁ = Tensor.pure u y z + fun i j o => x i * N j o := hN
    have hflat := tensorRank_le_rank_flatSecond_add_one_of_eq T₁ u x y z N hN'
    have hadd := tensorRank_directSum_of_tensorRank_le_rank_flat_add_one T (T' := T₁)
      (Or.inr (Or.inl hflat))
    have hcard := Finset.card_add_card_compl G
    rw [Fintype.card_fin] at hcard
    omega
  · push Not at hcase
    have hinf : LAB ⊓ LAC = ⊥ := by
      have := Submodule.finrank_sup_add_finrank_inf_eq LAB LAC
      rw [← Submodule.finrank_eq_zero]
      omega
    have := tensorRank_add_tensorRank_le_of_decomposition T T' D (fun t hb hc => by
      have h₁ : (fun i => D.a t (Fin.natAdd m i)) ∈ LAB ⊓ LAC :=
        ⟨Submodule.subset_span ⟨t, hb, rfl⟩, Submodule.subset_span ⟨t, hc, rfl⟩⟩
      rw [hinf] at h₁
      exact (Submodule.mem_bot F).mp h₁)
    omega

/-- Let `T'` be a tensor whose rank is at most the rank of the flattening plus two in two of its
three modes. Then the rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor
`T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flat_add_two (T : Tensor m n k F)
    {T' : Tensor m' n' k' F}
    (h : (tensorRank T' ≤ T'.flatSecond.rank + 2 ∧ tensorRank T' ≤ T'.flatThird.rank + 2) ∨
      (tensorRank T' ≤ T'.flatThird.rank + 2 ∧ tensorRank T' ≤ T'.flatFirst.rank + 2) ∨
      (tensorRank T' ≤ T'.flatFirst.rank + 2 ∧ tensorRank T' ≤ T'.flatSecond.rank + 2)) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases h with ⟨h₂, h₃⟩ | ⟨h₃, h₁⟩ | ⟨h₁, h₂⟩
  · exact tensorRank_directSum_of_tensorRank_le_rank_flatSecond_flatThird_add_two T h₂ h₃
  · have hc := tensorRank_directSum_of_tensorRank_le_rank_flatSecond_flatThird_add_two T.cycle
      (T' := T'.cycle) (by rw [tensorRank_cycle]; exact h₃) (by rw [tensorRank_cycle]; exact h₁)
    rwa [← Tensor.directSum_cycle, tensorRank_cycle, tensorRank_cycle, tensorRank_cycle] at hc
  · have hc := tensorRank_directSum_of_tensorRank_le_rank_flatSecond_flatThird_add_two T.cycle.cycle
      (T' := T'.cycle.cycle) (by rw [tensorRank_cycle, tensorRank_cycle]; exact h₁)
      (by rw [tensorRank_cycle, tensorRank_cycle]; exact h₂)
    rwa [← Tensor.directSum_cycle, ← Tensor.directSum_cycle, tensorRank_cycle, tensorRank_cycle,
      tensorRank_cycle, tensorRank_cycle, tensorRank_cycle, tensorRank_cycle] at hc

/-! Summands of rank five. -/

/-- The rank of a tensor is at most the product of the ranks of any two of its flattenings. -/
theorem tensorRank_le_mul_rank_flat (T' : Tensor m' n' k' F) :
    tensorRank T' ≤ T'.flatFirst.rank * T'.flatSecond.rank ∧
      tensorRank T' ≤ T'.flatSecond.rank * T'.flatThird.rank ∧
      tensorRank T' ≤ T'.flatThird.rank * T'.flatFirst.rank := by
  obtain ⟨T₁, U₁, V₁, hU₁, hV₁⟩ := exists_compress_first T' rfl
  obtain ⟨T₂, U₂, V₂, hU₂, hV₂⟩ := exists_compress_first T'.cycle rfl
  obtain ⟨T₃, U₃, V₃, hU₃, hV₃⟩ := exists_compress_first T'.cycle.cycle rfl
  have e₁ : Tensor.mapFirst (U₁ * V₁) T' = T' := by
    rw [← Tensor.mapFirst_mapFirst, hV₁, hU₁]
  have e₂ : Tensor.mapSecond (U₂ * V₂) T' = T' := by
    have e : Tensor.mapFirst (U₂ * V₂) T'.cycle = T'.cycle := by
      rw [← Tensor.mapFirst_mapFirst, hV₂, hU₂]
    calc Tensor.mapSecond (U₂ * V₂) T' = (Tensor.mapFirst (U₂ * V₂) T'.cycle).cycle.cycle := rfl
      _ = T' := by rw [e]; rfl
  have e₃ : Tensor.mapThird (U₃ * V₃) T' = T' := by
    have e : Tensor.mapFirst (U₃ * V₃) T'.cycle.cycle = T'.cycle.cycle := by
      rw [← Tensor.mapFirst_mapFirst, hV₃, hU₃]
    calc Tensor.mapThird (U₃ * V₃) T' = (Tensor.mapFirst (U₃ * V₃) T'.cycle.cycle).cycle := rfl
      _ = T' := by rw [e]; rfl
  have hT : T' = (T'.transform V₁ V₂ V₃).transform U₁ U₂ U₃ := by
    rw [Tensor.transform_transform]
    simp only [Tensor.transform, e₃, e₂, e₁]
  have hle : tensorRank T' ≤ tensorRank (T'.transform V₁ V₂ V₃) := by
    conv_lhs => rw [hT]
    exact tensorRank_transform_le _ _ _ _
  exact ⟨hle.trans (tensorRank_le_mul_left _), hle.trans (tensorRank_le_mul_right _),
    hle.trans (tensorRank_le_mul_outer _)⟩

/-- Let `T'` be a tensor of rank at most five. Then the rank of `T ⊕ T'` is the rank of `T` plus the
rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_five (T : Tensor m n k F) {T' : Tensor m' n' k' F}
    (h : tensorRank T' ≤ 5) : tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases Nat.lt_or_ge (tensorRank T') 5 with hlt | hge
  · exact tensorRank_directSum_of_tensorRank_le_four T (by omega)
  have h5 : tensorRank T' = 5 := le_antisymm h hge
  by_cases hbig : 4 ≤ T'.flatFirst.rank ∨ 4 ≤ T'.flatSecond.rank ∨ 4 ≤ T'.flatThird.rank
  · apply tensorRank_directSum_of_tensorRank_le_rank_flat_add_one T
    omega
  push Not at hbig
  obtain ⟨b₁, b₂, b₃⟩ := tensorRank_le_mul_rank_flat T'
  have key : ∀ a b : ℕ, a ≤ 2 → b ≤ 2 → a * b ≤ 4 := fun a b ha hb =>
    (Nat.mul_le_mul ha hb).trans (by norm_num)
  have f₁ : 3 ≤ T'.flatFirst.rank ∨ 3 ≤ T'.flatSecond.rank := by
    by_contra hc
    push Not at hc
    have := key _ _ (Nat.lt_succ_iff.mp hc.1) (Nat.lt_succ_iff.mp hc.2)
    omega
  have f₂ : 3 ≤ T'.flatSecond.rank ∨ 3 ≤ T'.flatThird.rank := by
    by_contra hc
    push Not at hc
    have := key _ _ (Nat.lt_succ_iff.mp hc.1) (Nat.lt_succ_iff.mp hc.2)
    omega
  have f₃ : 3 ≤ T'.flatThird.rank ∨ 3 ≤ T'.flatFirst.rank := by
    by_contra hc
    push Not at hc
    have := key _ _ (Nat.lt_succ_iff.mp hc.1) (Nat.lt_succ_iff.mp hc.2)
    omega
  apply tensorRank_directSum_of_tensorRank_le_rank_flat_add_two T
  omega

/-- Let `T` be a tensor of rank at most five. Then the rank of `T ⊕ T'` is the rank of `T` plus the
rank of `T'`, for every tensor `T'` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_five_left {T : Tensor m n k F}
    (T' : Tensor m' n' k' F) (h : tensorRank T ≤ 5) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rw [← tensorRank_directSum_comm, tensorRank_directSum_of_tensorRank_le_five T' h, add_comm]

/-- Additivity holds over every field whenever one of the two summands has rank at most five. If
the smaller of the ranks of `T` and `T'` is at most five, then the rank of `T ⊕ T'` is the rank of
`T` plus the rank of `T'`. -/
theorem tensorRank_directSum_of_min_le_five (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    (h : min (tensorRank T) (tensorRank T') ≤ 5) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases le_total (tensorRank T) (tensorRank T') with hle | hle
  · exact tensorRank_directSum_of_tensorRank_le_five_left T' (by omega)
  · exact tensorRank_directSum_of_tensorRank_le_five T (by omega)

end Field

end OpenTanuki
