import OpenTanuki.Additivity.ExplicitPair.StripBounds.AugmentedLinear

/-!
# Strip bounds: counting transcendence degrees for the joint span

Let `K ⊆ Ω` be fields. Let `x_h ∈ Ω^N`, `y_h ∈ Ω^M`, `ξ_h ∈ Ω^{N'}` and `η_h ∈ Ω^{M'}`, `h < q`,
be vectors whose coordinates are algebraically independent over `K`. Let `P = (Φ; Gr)` and
`Q = (Φ'; Gr')` be matrices with `f + a` and `g + b` rows, where `Φ` and `Φ'` have full row
ranks `f` and `g`, and let `A` and `B` be matrices with `a` and `b` rows of full row rank. The
*joint span* is the span of the pair products `(P x_h)(Q y_h)ᵀ` and of the shifted sums
`(0, A ξ_h)(Q y_h)ᵀ + (P x_h)(0, B η_h)ᵀ` (`shiftGens`). Suppose that all entries of `Φ`, `Gr`,
`Φ'`, `Gr'`, `A` and `B` lie in an intermediate field `K_c` of transcendence degree at most `C₀`
over `K`. This module proves the group bound for the dimension `R₀` of the joint span
(`groups_count`): for `k > 0`,

`⌊(q + lower - R₀) / k⌋ (k (a + b) + ρ - R₀ - ε_k) ≤ C₀`,

where `lower` is at most the pair rank of the `P x_h` and `Q y_h`, `ρ` bounds the pair rank after
the quotient by the vectors of any group of `k` indices, and `ε_k` is the overlap penalty
`ProfileCheck.overlapPenalty k f g`.

The proof counts transcendence degrees along a tower of fields.

* Linear conditions (`trdeg_add_le_of_mem_span`). Let `C_c` and `Ψ_t` be families of matrices
  with entries in an intermediate field `E`, and let `∑ z_t Ψ_t` lie in the span `V` of the `C_c`.
  Then `trdeg_E E(z) ≤ |t| - (dim (Ψ + V) - dim V)`.
* Intersections with a fixed subspace (`trdeg_adjoin_le_of_rank_mul`). If `Φ` has rank `f` and
  entries in `E`, the entries of an `N × k` matrix `X` have transcendence degree at most
  `ρ (f + k - ρ) + (N - f) k` over `E`, where `ρ` is the rank of `Φ X`. For `ρ = k - α` this is a
  loss of `α (f + α - k)` degrees of freedom (`loss_identity`).
* Independence from transcendence degree (`algebraicIndependent_of_card_le_trdeg`,
  `algebraicIndependent_mul`, `mulVec_injective_of_algebraicIndependent`). A finite family whose
  field has transcendence degree at least its size is algebraically independent. Matrices of full
  row rank over `E` keep the algebraic independence of the entries of a matrix, and a tall matrix
  with algebraically independent entries has independent columns.
* Annihilators and right inverses over a subfield (`exists_left_annihilator_mem`,
  `exists_right_inverse_mem`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki Cardinal



section Locus

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- A finite transcendence degree is a natural number. -/
theorem exists_trdeg_eq_nat (E : IntermediateField K Ω) {ι : Type*} [Fintype ι] (z : ι → Ω) :
    ∃ t : ℕ, Algebra.trdeg E (IntermediateField.adjoin E (Set.range z)) = t :=
  Cardinal.lt_aleph0.mp (trdeg_adjoin_range_lt_aleph0 (F := E) z)

/-- Linear conditions over a subfield. Let `E` be an intermediate field of `Ω / K`, and let `C_c`
and `Ψ_t` be families of `m × n` matrices with entries in `E`. Let `z` be a vector indexed by the
`Ψ_t` such that `∑ z_t Ψ_t` lies in the span `V` of the `C_c`. Then the coordinates of `z`
generate a field of transcendence degree at most `|ν| - (dim (Ψ + V) - dim V)` over `E`, where
`Ψ` is the span of the `Ψ_t` and `ν` indexes them. -/
theorem trdeg_add_le_of_mem_span (E : IntermediateField K Ω) {μ ν : Type*} [Fintype μ]
    [Fintype ν] [DecidableEq ν] {m n : ℕ} (C : μ → Matrix (Fin m) (Fin n) Ω)
    (hC : ∀ c i j, C c i j ∈ E) (Ψ : ν → Matrix (Fin m) (Fin n) Ω) (hΨ : ∀ t i j, Ψ t i j ∈ E)
    (z : ν → Ω) (hz : ∑ t, z t • Ψ t ∈ Submodule.span Ω (Set.range C)) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range z)) +
      ((finrank Ω ↥(Submodule.span Ω (Set.range Ψ) ⊔ Submodule.span Ω (Set.range C)) -
        finrank Ω (Submodule.span Ω (Set.range C)) : ℕ) : Cardinal) ≤ (Fintype.card ν : ℕ) := by
  classical
  obtain ⟨κ, ι₀, hι₀, hspan, hli⟩ := exists_linearIndependent' Ω C
  have : Finite κ := Finite.of_injective ι₀ hι₀
  have : Fintype κ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = finrank Ω (Submodule.span Ω (Set.range C)) := by
    rw [← finrank_span_eq_card hli, hspan]
  rw [← hspan] at hz
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun Ω |>.mp hz
  -- The combined family and the combined vector.
  let F : ν ⊕ κ → Matrix (Fin m) (Fin n) Ω := Sum.elim Ψ fun i => -C (ι₀ i)
  let w : ν ⊕ κ → Ω := Sum.elim z c
  have hFw : ∑ p, w p • F p = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [w, F, Sum.elim_inl, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib]
    simp only [Function.comp] at hc
    rw [← hc, add_neg_cancel]
  let 𝒜 : Matrix (Fin m × Fin n) (ν ⊕ κ) Ω := Matrix.of fun p t => F t p.1 p.2
  have h𝒜 : 𝒜 *ᵥ w = 0 := by
    funext p
    have := congrFun (congrFun hFw p.1) p.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
    simp only [𝒜, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have h𝒜E : ∀ p t, 𝒜 p t ∈ E := by
    rintro p (t | i)
    · exact hΨ t p.1 p.2
    · exact neg_mem (hC (ι₀ i) p.1 p.2)
  have hker := trdeg_adjoin_le_of_mulVec_eq_zero E 𝒜 h𝒜E w h𝒜
  -- The rank of the combined matrix.
  have hrank : 𝒜.rank = finrank Ω ↥(Submodule.span Ω (Set.range Ψ) ⊔
      Submodule.span Ω (Set.range C)) := by
    rw [← Matrix.rank_transpose]
    have e1 : 𝒜ᵀ = Matrix.of fun t (p : Fin m × Fin n) => F t p.1 p.2 := rfl
    have hneg : Submodule.span Ω (Set.range fun i => -C (ι₀ i)) =
        Submodule.span Ω (Set.range (C ∘ ι₀)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact neg_mem (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have : -(-C (ι₀ i)) ∈ Submodule.span Ω (Set.range fun i => -C (ι₀ i)) :=
          neg_mem (Submodule.subset_span ⟨i, rfl⟩)
        simpa using this
    rw [e1, rank_flatten_eq_finrank_span, Set.Sum.elim_range, Submodule.span_union, hneg, hspan]
  -- Monotonicity in the generating set.
  have hmono : Algebra.trdeg E (IntermediateField.adjoin E (Set.range z)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range w)) := by
    refine trdeg_adjoin_le_of_subset_adjoin ?_
    rintro _ ⟨t, rfl⟩
    exact IntermediateField.subset_adjoin E _ ⟨Sum.inl t, rfl⟩
  have hle : finrank Ω (Submodule.span Ω (Set.range C)) ≤ finrank Ω ↥(Submodule.span Ω
      (Set.range Ψ) ⊔ Submodule.span Ω (Set.range C)) := Submodule.finrank_mono le_sup_right
  have hwidth : 𝒜.rank ≤ Fintype.card (ν ⊕ κ) := Matrix.rank_le_card_width 𝒜
  obtain ⟨t, ht⟩ := exists_trdeg_eq_nat E z
  rw [ht] at hmono ⊢
  have h2 := hmono.trans hker
  rw [Fintype.card_sum, hκ, hrank] at h2
  rw [Fintype.card_sum, hκ, hrank] at hwidth
  have h3 : t + (finrank Ω ↥(Submodule.span Ω (Set.range Ψ) ⊔ Submodule.span Ω (Set.range C)) -
      finrank Ω (Submodule.span Ω (Set.range C))) ≤ Fintype.card ν := by
    have := (Nat.cast_le (α := Cardinal)).mp h2
    omega
  exact_mod_cast h3

end Locus

section Loss

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- The loss of transcendence degree from an intersection with a fixed subspace. Let `E` be an
intermediate field of `Ω / K` and `Φ` an `f × N` matrix of rank `f` with entries in `E`. For
every `N × k` matrix `X`, the entries of `X` generate a field of transcendence degree at most
`ρ (f + k - ρ) + (N - f) k` over `E`, where `ρ` is the rank of `Φ X`. -/
theorem trdeg_adjoin_le_of_rank_mul (E : IntermediateField K Ω) {f N k : ℕ}
    (Φ : Matrix (Fin f) (Fin N) Ω) (hΦ : ∀ i j, Φ i j ∈ E) (hrank : f ≤ Φ.rank)
    (X : Matrix (Fin N) (Fin k) Ω) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range fun p : Fin N × Fin k => X p.1 p.2)) ≤
      ((Φ * X).rank * (f + k - (Φ * X).rank) + (N - f) * k : ℕ) := by
  classical
  set Y := Φ * X with hY
  set ρ := Y.rank
  obtain ⟨e, he⟩ := exists_cols_det_ne_zero Φ hrank
  have heinj : Function.Injective e := by
    intro i i' hii'
    by_contra hne
    exact he (Matrix.det_zero_of_column_eq hne (by intro c; simp [hii']))
  set W := Φ.submatrix id e
  have hWinv : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W (isUnit_iff_ne_zero.mpr he)
  -- The two generating sets.
  let Ty : Set Ω := Set.range fun p : Fin f × Fin k => Y p.1 p.2
  let Tc : Set Ω := Set.range fun p : {c : Fin N // c ∉ Set.range e} × Fin k => X p.1 p.2
  have hsub : (Set.range fun p : Fin N × Fin k => X p.1 p.2) ⊆
      IntermediateField.adjoin E (Ty ∪ Tc) := by
    rintro _ ⟨⟨c, r⟩, rfl⟩
    by_cases hc : c ∈ Set.range e
    swap
    · exact IntermediateField.subset_adjoin E _ (Or.inr ⟨(⟨c, hc⟩, r), rfl⟩)
    obtain ⟨i, rfl⟩ := hc
    show X (e i) r ∈ _
    set A := IntermediateField.adjoin E (Ty ∪ Tc)
    have hEA : ∀ x ∈ E, x ∈ A := fun x hx =>
      IntermediateField.algebraMap_mem A (⟨x, hx⟩ : E)
    -- `W` times the pivot part equals `Y` minus the free part.
    have hsplit : ∀ i', ∑ i'', W i' i'' * X (e i'') r =
        Y i' r - ∑ c ∈ (Finset.univ.image e)ᶜ, Φ i' c * X c r := by
      intro i'
      have h1 : Y i' r = ∑ c, Φ i' c * X c r := by rw [hY, Matrix.mul_apply]
      rw [h1, ← Finset.sum_add_sum_compl (Finset.univ.image e), Finset.sum_image
        (fun a _ b _ h => heinj h)]
      simp [W]
    have hcol : (fun i'' => X (e i'') r) = W⁻¹ *ᵥ (fun i' => Y i' r -
        ∑ c ∈ (Finset.univ.image e)ᶜ, Φ i' c * X c r) := by
      have : (fun i' => Y i' r - ∑ c ∈ (Finset.univ.image e)ᶜ, Φ i' c * X c r) =
          W *ᵥ (fun i'' => X (e i'') r) := by
        funext i'
        rw [← hsplit i']
        rfl
      rw [this, Matrix.mulVec_mulVec, hWinv, Matrix.one_mulVec]
    have hval : X (e i) r = (W⁻¹ *ᵥ (fun i' => Y i' r -
        ∑ c ∈ (Finset.univ.image e)ᶜ, Φ i' c * X c r)) i := congrFun hcol i
    rw [hval]
    simp only [Matrix.mulVec, dotProduct]
    refine sum_mem fun i' _ => mul_mem (hEA _ (inv_apply_mem_of_forall_mem W
      (fun a b => hΦ _ _) i i')) (sub_mem ?_ (sum_mem fun c hc => mul_mem (hEA _ (hΦ _ _)) ?_))
    · exact IntermediateField.subset_adjoin E _ (Or.inl ⟨(i', r), rfl⟩)
    · have hc' : c ∉ Set.range e := by
        intro ⟨a, ha⟩
        apply Finset.mem_compl.mp hc
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
      exact IntermediateField.subset_adjoin E _ (Or.inr ⟨(⟨c, hc'⟩, r), rfl⟩)
  have hY1 : Algebra.trdeg E (IntermediateField.adjoin E Ty) ≤ (ρ * (f + k - ρ) : ℕ) :=
    trdeg_adjoin_matrix_entries_le Y le_rfl (Matrix.rank_le_height Y) (Matrix.rank_le_width Y)
  have hY2 : Algebra.trdeg E (IntermediateField.adjoin E Tc) ≤ ((N - f) * k : ℕ) := by
    refine (trdeg_adjoin_le_cardinalMk _).trans ((cardinalMk_range_le_card _).trans ?_)
    rw [Fintype.card_prod, Fintype.card_subtype_compl, Set.card_range_of_injective heinj,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  calc Algebra.trdeg E (IntermediateField.adjoin E (Set.range fun p : Fin N × Fin k => X p.1 p.2))
      ≤ Algebra.trdeg E (IntermediateField.adjoin E (Ty ∪ Tc)) :=
        trdeg_adjoin_le_of_subset_adjoin hsub
    _ ≤ Algebra.trdeg E (IntermediateField.adjoin E Ty) +
        Algebra.trdeg E (IntermediateField.adjoin E Tc) := trdeg_adjoin_union_le _ _
    _ ≤ (ρ * (f + k - ρ) : ℕ) + ((N - f) * k : ℕ) := add_le_add hY1 hY2
    _ = _ := by push_cast; rfl

end Loss


section Independence

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- A finite family whose field has transcendence degree at least its size is algebraically
independent. -/
theorem algebraicIndependent_of_card_le_trdeg {F : Type*} [Field F] [Algebra F Ω] {ι : Type*}
    [Fintype ι] (u : ι → Ω)
    (h : (Fintype.card ι : Cardinal) ≤ Algebra.trdeg F (IntermediateField.adjoin F (Set.range u))) :
    AlgebraicIndependent F u := by
  classical
  set M := AlgebraicIndependent.matroid F Ω
  have hc : Algebra.trdeg F (IntermediateField.adjoin F (Set.range u)) = M.cRk (Set.range u) :=
    trdeg_adjoin_eq_cRk _
  have h1 : M.cRk (Set.range u) ≤ Cardinal.mk (Set.range u) := M.cRk_le_cardinalMk _
  have h2 : Cardinal.mk (Set.range u) ≤ (Fintype.card ι : Cardinal) := cardinalMk_range_le_card u
  have heq : M.cRk (Set.range u) = Cardinal.mk (Set.range u) :=
    le_antisymm h1 (h2.trans (h.trans hc.le))
  have hind : M.Indep (Set.range u) := by
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range u), ← Matroid.toENat_cRk_eq,
      heq, Set.toENat_cardinalMk]
  have hcard : (Fintype.card ι : Cardinal) ≤ Cardinal.mk (Set.range u) :=
    h.trans (hc.le.trans h1)
  have hinj : Function.Injective u := by
    have hb := (Set.rangeFactorization_surjective (f := u)).bijective_of_nat_card_le (by
      have := Cardinal.toNat_le_toNat hcard (Cardinal.mk_lt_aleph0_iff.mpr (Set.finite_range u))
      simpa [Nat.card_eq_fintype_card] using this)
    intro i j hij
    exact hb.1 (Subtype.ext hij)
  rw [← algebraicIndependent_subtype_range hinj]
  exact hind

/-- Recovering a vector from its image under a matrix with an invertible block. Let `Φ` be an
`f × N` matrix with entries in an intermediate field `E`, and let the columns `e` of `Φ` form an
invertible block. Then every coordinate of `v ∈ Ω^N` lies in the field generated over `E` by the
coordinates of `Φ v` and the coordinates of `v` outside `e`. -/
theorem mem_adjoin_of_mulVec (E : IntermediateField K Ω) {f N : ℕ} (Φ : Matrix (Fin f) (Fin N) Ω)
    (hΦ : ∀ i j, Φ i j ∈ E) (e : Fin f → Fin N) (he : (Φ.submatrix id e).det ≠ 0)
    (v : Fin N → Ω) (c : Fin N) :
    v c ∈ IntermediateField.adjoin E (Set.range (Φ *ᵥ v) ∪
      Set.range fun c' : {c' : Fin N // c' ∉ Set.range e} => v c'.1) := by
  classical
  have heinj : Function.Injective e := by
    intro i i' hii'
    by_contra hne
    exact he (Matrix.det_zero_of_column_eq hne (by intro r; simp [hii']))
  set A := IntermediateField.adjoin E (Set.range (Φ *ᵥ v) ∪
      Set.range fun c' : {c' : Fin N // c' ∉ Set.range e} => v c'.1)
  have hEA : ∀ z ∈ E, z ∈ A := fun z hz => IntermediateField.algebraMap_mem A (⟨z, hz⟩ : E)
  by_cases hc : c ∈ Set.range e
  swap
  · exact IntermediateField.subset_adjoin E _ (Or.inr ⟨⟨c, hc⟩, rfl⟩)
  obtain ⟨i, rfl⟩ := hc
  set W := Φ.submatrix id e
  have hWinv : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W (isUnit_iff_ne_zero.mpr he)
  have hsplit : ∀ i', ∑ i'', W i' i'' * v (e i'') =
      (Φ *ᵥ v) i' - ∑ c ∈ (Finset.univ.image e)ᶜ, Φ i' c * v c := by
    intro i'
    have h1 : (Φ *ᵥ v) i' = ∑ c, Φ i' c * v c := rfl
    rw [h1, ← Finset.sum_add_sum_compl (Finset.univ.image e), Finset.sum_image
      (fun a _ b _ h => heinj h)]
    simp [W]
  have hcol : (fun i'' => v (e i'')) = W⁻¹ *ᵥ (fun i' => (Φ *ᵥ v) i' -
      ∑ c ∈ (Finset.univ.image e)ᶜ, Φ i' c * v c) := by
    have : (fun i' => (Φ *ᵥ v) i' - ∑ c ∈ (Finset.univ.image e)ᶜ, Φ i' c * v c) =
        W *ᵥ (fun i'' => v (e i'')) := by
      funext i'
      rw [← hsplit i']
      rfl
    rw [this, Matrix.mulVec_mulVec, hWinv, Matrix.one_mulVec]
  rw [show v (e i) = _ from congrFun hcol i]
  simp only [Matrix.mulVec, dotProduct]
  refine sum_mem fun i' _ => mul_mem (hEA _ (inv_apply_mem_of_forall_mem W
    (fun a b => hΦ _ _) i i')) (sub_mem ?_ (sum_mem fun c hc => mul_mem (hEA _ (hΦ _ _)) ?_))
  · exact IntermediateField.subset_adjoin E _ (Or.inl ⟨i', rfl⟩)
  · have hc' : c ∉ Set.range e := by
      intro ⟨a, ha⟩
      apply Finset.mem_compl.mp hc
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
    exact IntermediateField.subset_adjoin E _ (Or.inr ⟨⟨c, hc'⟩, rfl⟩)

/-- A left annihilator with entries in a subfield. Let `X` be an `N × k` matrix with entries in an
intermediate field `E`, and let `r + rank X = N`. Then some `r × N` matrix `R` of rank `r` with
entries in `E` satisfies `R X = 0`. -/
theorem exists_left_annihilator_mem (E : IntermediateField K Ω) {N k r : ℕ}
    (X : Matrix (Fin N) (Fin k) Ω) (hX : ∀ i j, X i j ∈ E) (hr : r + X.rank = N) :
    ∃ R : Matrix (Fin r) (Fin N) Ω, (∀ i j, R i j ∈ E) ∧ r ≤ R.rank ∧ R * X = 0 := by
  classical
  let X' : Matrix (Fin N) (Fin k) E := fun i j => ⟨X i j, hX i j⟩
  have hXX' : X = X'.map E.val := by ext i j; rfl
  have hrank' : X'.rank = X.rank := by
    rw [hXX']
    exact (rank_map_of_field E.val X').symm
  have hκ : finrank E (LinearMap.ker X'ᵀ.mulVecLin) = r := by
    have h1 := LinearMap.finrank_range_add_finrank_ker X'ᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at h1
    have h2 : X'ᵀ.rank = finrank E (LinearMap.range X'ᵀ.mulVecLin) := rfl
    rw [Matrix.rank_transpose] at h2
    omega
  set κ := LinearMap.ker X'ᵀ.mulVecLin
  let b : Basis (Fin r) E κ := Module.finBasisOfFinrankEq E κ hκ
  let R' : Matrix (Fin r) (Fin N) E := Matrix.of fun i c => (b i : Fin N → E) c
  have hR'X : R' * X' = 0 := by
    ext i j
    have hb := (b i).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb
    have := congrFun hb j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at this
    simp only [R', Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [← this]
    exact congrArg _ (Finset.sum_congr rfl fun c _ => mul_comm _ _)
  have hR'rank : R'.rank = r := by
    have hli0 : LinearIndependent E (κ.subtype ∘ b) :=
      b.linearIndependent.map' κ.subtype (Submodule.ker_subtype _)
    have hli : LinearIndependent E R'.row := hli0
    rw [hli.rank_matrix, Fintype.card_fin]
  refine ⟨R'.map E.val, fun i j => (R' i j).2, ?_, ?_⟩
  · rw [rank_map_of_field, hR'rank]
  · rw [hXX', ← Matrix.map_mul, hR'X, Matrix.map_zero _ (map_zero E.val)]

/-- A right inverse with entries in a subfield. A matrix `R` of full row rank `r` with entries in
an intermediate field `E` has a right inverse with entries in `E`. -/
theorem exists_right_inverse_mem (E : IntermediateField K Ω) {r N : ℕ}
    (R : Matrix (Fin r) (Fin N) Ω) (hR : ∀ i j, R i j ∈ E) (hrank : r ≤ R.rank) :
    ∃ S : Matrix (Fin N) (Fin r) Ω, (∀ i j, S i j ∈ E) ∧ R * S = 1 := by
  classical
  obtain ⟨e, he⟩ := exists_cols_det_ne_zero R hrank
  set W := R.submatrix id e
  let Sel : Matrix (Fin N) (Fin r) Ω := Matrix.of fun c i => if c = e i then 1 else 0
  have hRSel : R * Sel = W := by
    ext i j
    simp [Sel, W, Matrix.mul_apply]
  refine ⟨Sel * W⁻¹, fun c j => ?_, ?_⟩
  · simp only [Sel, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    refine sum_mem fun i _ => ?_
    split_ifs
    · exact inv_apply_mem_of_forall_mem W (fun a b => hR _ _) i j
    · exact zero_mem E
  · rw [← Matrix.mul_assoc, hRSel, Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr he)]

end Independence


section Generic

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Images of independent coordinates under a matrix of full row rank. Let `R` be an `a × N`
matrix of rank `a` with entries in an intermediate field `E`, and let the entries of an
`N × γ` matrix `X` be algebraically independent over `E`. Then so are the entries of `R X`. -/
theorem algebraicIndependent_mul (E : IntermediateField K Ω) {a N : ℕ} {γ : Type*} [Fintype γ]
    (R : Matrix (Fin a) (Fin N) Ω) (hR : ∀ i j, R i j ∈ E) (hrank : a ≤ R.rank)
    (X : Matrix (Fin N) γ Ω) (hX : AlgebraicIndependent E fun p : Fin N × γ => X p.1 p.2) :
    AlgebraicIndependent E fun p : Fin a × γ => (R * X) p.1 p.2 := by
  classical
  obtain ⟨e, he⟩ := exists_cols_det_ne_zero R hrank
  have heinj : Function.Injective e := by
    intro i i' hii'
    by_contra hne
    exact he (Matrix.det_zero_of_column_eq hne (by intro r; simp [hii']))
  let Tc : Set Ω := Set.range fun p : {c : Fin N // c ∉ Set.range e} × γ => X p.1.1 p.2
  have hsub : Set.range (fun p : Fin N × γ => X p.1 p.2) ⊆ IntermediateField.adjoin E
      (Set.range (fun p : Fin a × γ => (R * X) p.1 p.2) ∪ Tc) := by
    rintro _ ⟨⟨c, r⟩, rfl⟩
    have hmem := mem_adjoin_of_mulVec E R hR e he (fun c => X c r) c
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hmem
    rintro _ (⟨i, rfl⟩ | ⟨c', rfl⟩)
    · refine IntermediateField.subset_adjoin E _ (Or.inl ⟨(i, r), ?_⟩)
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · exact IntermediateField.subset_adjoin E _ (Or.inr ⟨(c', r), rfl⟩)
  refine algebraicIndependent_of_card_le_trdeg _ ?_
  have h1 := card_le_trdeg_of_mem hX (IntermediateField.adjoin E
    (Set.range fun p : Fin N × γ => X p.1 p.2)) (fun i => IntermediateField.subset_adjoin E _ ⟨i, rfl⟩)
  have h2 := (trdeg_adjoin_le_of_subset_adjoin hsub).trans (trdeg_adjoin_union_le _ Tc)
  have h3 : Algebra.trdeg E (IntermediateField.adjoin E Tc) ≤ (((N - a) * Fintype.card γ : ℕ) :
      Cardinal) := by
    refine (trdeg_adjoin_le_cardinalMk _).trans ((cardinalMk_range_le_card _).trans ?_)
    rw [Fintype.card_prod, Fintype.card_subtype_compl, Set.card_range_of_injective heinj,
      Fintype.card_fin, Fintype.card_fin]
  obtain ⟨t, ht⟩ := exists_trdeg_eq_nat E fun p : Fin a × γ => (R * X) p.1 p.2
  rw [ht] at h2 ⊢
  have h4 := h1.trans (h2.trans (add_le_add le_rfl h3))
  simp only [Fintype.card_prod, Fintype.card_fin] at h4 ⊢
  have h5 : N * Fintype.card γ ≤ t + (N - a) * Fintype.card γ := by exact_mod_cast h4
  have haN : a ≤ N := hrank.trans (Matrix.rank_le_width R)
  have h6 : a * Fintype.card γ + (N - a) * Fintype.card γ = N * Fintype.card γ := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' haN]
  exact_mod_cast (by omega : a * Fintype.card γ ≤ t)

/-- A tall matrix with algebraically independent entries has independent columns. -/
theorem mulVec_injective_of_algebraicIndependent {a k : ℕ} (Y : Matrix (Fin a) (Fin k) Ω)
    (hk : k ≤ a) (hY : AlgebraicIndependent K fun p : Fin a × Fin k => Y p.1 p.2) :
    Function.Injective Y.mulVec := by
  classical
  set Yt : Matrix (Fin k) (Fin k) Ω := Y.submatrix (Fin.castLE hk) id
  have hYt : AlgebraicIndependent K fun p : Fin k × Fin k => Yt p.1 p.2 :=
    hY.comp (fun p : Fin k × Fin k => (Fin.castLE hk p.1, p.2)) (by
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.castLE_injective hk h.1) h.2)
  have hdet : Yt.det ≠ 0 := by
    have hne := Matrix.det_mvPolynomialX_ne_zero (Fin k) K
    have hmap : (MvPolynomial.aeval fun p : Fin k × Fin k => Yt p.1 p.2)
        (Matrix.mvPolynomialX (Fin k) (Fin k) K).det = Yt.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [Matrix.mvPolynomialX]
    rw [← hmap]
    intro h0
    exact hne (hYt (by rw [h0, map_zero]))
  have hker : ∀ v, Y *ᵥ v = 0 → v = 0 := by
    intro v hv
    refine Matrix.eq_zero_of_mulVec_eq_zero hdet ?_
    funext i
    have := congrFun hv (Fin.castLE hk i)
    simpa [Yt, Matrix.mulVec, dotProduct] using this
  intro v w hvw
  have := hker (v - w) (by rw [Matrix.mulVec_sub, hvw, sub_self])
  exact sub_eq_zero.mp this

end Generic


section Count

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- All coordinates of the four families of vectors. -/
def allCoords {q N M N' M' : ℕ} (x : Fin q → Fin N → Ω) (y : Fin q → Fin M → Ω)
    (ξ : Fin q → Fin N' → Ω) (η : Fin q → Fin M' → Ω) :
    Fin q × ((Fin N ⊕ Fin M) ⊕ (Fin N' ⊕ Fin M')) → Ω :=
  fun c => Sum.elim (Sum.elim (x c.1) (y c.1)) (Sum.elim (ξ c.1) (η c.1)) c.2

/-- The arithmetic of the loss. If `ρ ≤ f`, `ρ ≤ k` and `f ≤ N`, then
`ρ (f + k - ρ) + (N - f) k + (k - ρ)(f + (k - ρ) - k) = k N`. -/
theorem loss_identity {f k N ρ : ℕ} (h1 : ρ ≤ f) (h2 : ρ ≤ k) (h3 : f ≤ N) :
    ρ * (f + k - ρ) + (N - f) * k + (k - ρ) * (f + (k - ρ) - k) = k * N := by
  obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le h3
  have e1 : ρ + f' + (ρ + k') - ρ = ρ + f' + k' := by omega
  have e2 : ρ + f' + N' - (ρ + f') = N' := by omega
  have e3 : ρ + k' - ρ = k' := by omega
  have e4 : ρ + f' + k' - (ρ + k') = f' := by omega
  rw [e1, e2, e3, e4]
  ring

/-- The overlap penalty bounds every admissible overlap: for `k - f ≤ α ≤ k` and
`k - g ≤ β ≤ k`, `α β ≤ ε_k + α (f + α - k) + β (g + β - k)`. -/
theorem le_overlapPenalty_add {k f g α β : ℕ} (hα1 : k - f ≤ α) (hα2 : α ≤ k) (hβ1 : k - g ≤ β)
    (hβ2 : β ≤ k) :
    α * β ≤ ProfileCheck.overlapPenalty k f g + (α * (f + α - k) + β * (g + β - k)) := by
  have hmem : α * β - (α * (f + α - k) + β * (g + β - k)) ∈
      (List.range' (k - f) (k + 1 - (k - f))).flatMap fun α =>
        (List.range' (k - g) (k + 1 - (k - g))).map fun β =>
          α * β - (α * (f + α - k) + β * (g + β - k)) := by
    refine List.mem_flatMap.mpr ⟨α, List.mem_range'_1.mpr ⟨hα1, by omega⟩, ?_⟩
    exact List.mem_map.mpr ⟨β, List.mem_range'_1.mpr ⟨hβ1, by omega⟩, rfl⟩
  have := ProfileCheck.le_maxList_of_mem hmem
  unfold ProfileCheck.overlapPenalty
  omega

/-- A coordinate of `(0, u)` lies in an intermediate field that contains the coordinates of `u`. -/
theorem append_zero_mem {E : IntermediateField K Ω} {f a : ℕ} (u : Fin a → Ω)
    (hu : ∀ t, u t ∈ E) (i : Fin (f + a)) : Fin.append (0 : Fin f → Ω) u i ∈ E := by
  refine Fin.addCases (fun i => ?_) (fun t => ?_) i
  · rw [Fin.append_left]
    exact zero_mem E
  · rw [Fin.append_right]
    exact hu t

/-- A coordinate of `M v` lies in an intermediate field that contains the entries of `M` and the
coordinates of `v`. -/
theorem mulVec_mem {E : IntermediateField K Ω} {m n : ℕ} (M : Matrix (Fin m) (Fin n) Ω)
    (v : Fin n → Ω) (hM : ∀ i j, M i j ∈ E) (hv : ∀ j, v j ∈ E) (i : Fin m) :
    (M *ᵥ v) i ∈ E := by
  simp only [Matrix.mulVec, dotProduct]
  exact sum_mem fun j _ => mul_mem (hM i j) (hv j)

end Count

section Groups

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- The loss of a group `σ` of `k` indices in one factor: with `α = k - rank (Φ X_σ)`, where `X_σ`
has the columns `x_{σ r}`, the loss is `α (f + α - k)`. -/
noncomputable def groupLoss {q N f k : ℕ} (Φ : Matrix (Fin f) (Fin N) Ω) (x : Fin q → Fin N → Ω)
    (σ : Fin k → Fin q) : ℕ :=
  (k - (Φ * groupMatrix x σ).rank) * (f + (k - (Φ * groupMatrix x σ).rank) - k)

/-- The condition count of a group `σ`: the dimension of the span of its shifted products plus
the joint span, minus the dimension of the joint span. -/
noncomputable def groupCond {q N M N' M' f a g b k : ℕ} (P : Matrix (Fin (f + a)) (Fin N) Ω)
    (Q : Matrix (Fin (g + b)) (Fin M) Ω) (A : Matrix (Fin a) (Fin N') Ω)
    (B : Matrix (Fin b) (Fin M') Ω) (x : Fin q → Fin N → Ω) (y : Fin q → Fin M → Ω)
    (ξ : Fin q → Fin N' → Ω) (η : Fin q → Fin M' → Ω) (σ : Fin k → Fin q) : ℕ :=
  finrank Ω ↥(Submodule.span Ω (Set.range (groupPsi P Q A B x y σ)) ⊔
      Submodule.span Ω (Set.range (shiftGens P Q A B x y ξ η))) -
    finrank Ω (Submodule.span Ω (Set.range (shiftGens P Q A B x y ξ η)))

/-- The chain of fields behind the group bounds. In the setting of `groups_count`, let `B` be a
set of indices such that the joint span lies in the pair span plus the span of the shifted sums of
`B`. Let `gr` be an injective map from `Fin m × Fin k` to the indices outside `B`, which gives `m`
disjoint groups of `k` indices. For a group `σ`, let `α` and `β` be `k` minus the ranks of `Φ X_σ`
and `Φ' Y_σ`, where `X_σ` and `Y_σ` have the columns `x_{σ r}` and `y_{σ r}`, let the loss be
`α (f + α - k) + β (g + β - k)` (`groupLoss`), and let the condition count be
`dim (T_σ + L) - dim L` for the span `T_σ` of the shifted products of the group and the joint span
`L` (`groupCond`). Then the losses and the condition counts of all the groups sum to at most `C₀`.
-/
theorem chain_count (Kc : IntermediateField K Ω) {C₀ : ℕ} (hKc : Algebra.trdeg K Kc ≤ C₀)
    {q N M N' M' f a g b m k : ℕ} (x : Fin q → Fin N → Ω) (y : Fin q → Fin M → Ω)
    (ξ : Fin q → Fin N' → Ω) (η : Fin q → Fin M' → Ω)
    (hind : AlgebraicIndependent K (allCoords x y ξ η))
    (Φ : Matrix (Fin f) (Fin N) Ω) (Gr : Matrix (Fin a) (Fin N) Ω)
    (Φ' : Matrix (Fin g) (Fin M) Ω) (Gr' : Matrix (Fin b) (Fin M) Ω)
    (A : Matrix (Fin a) (Fin N') Ω) (B : Matrix (Fin b) (Fin M') Ω)
    (hΦ : ∀ i j, Φ i j ∈ Kc) (hGr : ∀ i j, Gr i j ∈ Kc) (hΦ' : ∀ i j, Φ' i j ∈ Kc)
    (hGr' : ∀ i j, Gr' i j ∈ Kc) (hA : ∀ i j, A i j ∈ Kc) (hB : ∀ i j, B i j ∈ Kc)
    (hΦr : f ≤ Φ.rank) (hΦr' : g ≤ Φ'.rank) (Bw : Finset (Fin q))
    (hBw : Submodule.span Ω (Set.range
        (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η)) ≤
      pairSpan (fun h => stackRows Φ Gr *ᵥ x h) (fun h => stackRows Φ' Gr' *ᵥ y h) ⊔
        Submodule.span Ω ((fun h => shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η
          (Sum.inr h)) '' Bw))
    (gr : Fin m × Fin k → Fin q) (hgr : Function.Injective gr) (hgrB : ∀ p, gr p ∉ Bw) :
    ∑ i, (groupLoss Φ x (fun r => gr (i, r)) + groupLoss Φ' y (fun r => gr (i, r))) +
      ∑ i, groupCond (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η (fun r => gr (i, r)) ≤
        C₀ := by
  classical
  set P := stackRows Φ Gr with hP
  set Q := stackRows Φ' Gr' with hQ
  set G := shiftGens P Q A B x y ξ η with hG
  set Lsp := Submodule.span Ω (Set.range G) with hLspdef
  set R₀ := finrank Ω Lsp with hR₀
  set S := pairSpan (fun h => P *ᵥ x h) (fun h => Q *ᵥ y h) with hS
  set d : Fin q → Matrix (Fin (f + a)) (Fin (g + b)) Ω := fun h => G (Sum.inr h) with hd
  have hBw2 : Lsp ≤ S ⊔ Submodule.span Ω (d '' ↑Bw) := hBw
  set σ : Fin m → Fin k → Fin q := fun i r => gr (i, r) with hσdef
  set T : Fin m → Submodule Ω (Matrix (Fin (f + a)) (Fin (g + b)) Ω) := fun i =>
    Submodule.span Ω (Set.range (groupPsi P Q A B x y (σ i))) with hTdef
  set ρx : Fin m → ℕ := fun i => (Φ * groupMatrix x (σ i)).rank with hρx
  set ρy : Fin m → ℕ := fun i => (Φ' * groupMatrix y (σ i)).rank with hρy
  have hmkq : m * k ≤ q := by simpa using Fintype.card_le_of_injective gr hgr
  -- The pieces of the coordinates.
  let R₁ : Fin m ⊕ ({h : Fin q // h ∉ Set.range gr} ⊕ {h : Fin q // h ∈ Bw}) → Set Ω :=
    Sum.elim (fun i => Set.range (fun c : Fin N × Fin k => groupMatrix x (σ i) c.1 c.2) ∪
        Set.range (fun c : Fin M × Fin k => groupMatrix y (σ i) c.1 c.2))
      (Sum.elim (fun h => Set.range (Sum.elim (x h.1) (y h.1)))
        (fun h => Set.range (Sum.elim (ξ h.1) (η h.1))))
  let R₃ : Fin m ⊕ {h : Fin q // h ∉ Set.range gr ∧ h ∉ Bw} → Set Ω :=
    Sum.elim (fun i => Set.range (groupCoords ξ η (σ i)))
      (fun h => Set.range (Sum.elim (ξ h.1) (η h.1)))
  set U₁ := ⋃ p, R₁ p with hU₁
  set U₃ := ⋃ p, R₃ p with hU₃
  set E₁ : IntermediateField Kc Ω := IntermediateField.adjoin Kc U₁ with hE₁
  have hU₁E : ∀ z ∈ U₁, z ∈ E₁ := fun z hz => IntermediateField.subset_adjoin Kc U₁ hz
  have hKcE : ∀ z ∈ Kc, z ∈ E₁ := fun z hz => IntermediateField.algebraMap_mem E₁ (⟨z, hz⟩ : Kc)
  have hxU : ∀ h c, x h c ∈ U₁ := by
    intro h c
    by_cases hh : h ∈ Set.range gr
    · obtain ⟨⟨i, r⟩, rfl⟩ := hh
      exact Set.mem_iUnion.mpr ⟨Sum.inl i, Or.inl ⟨(c, r), rfl⟩⟩
    · exact Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inl ⟨h, hh⟩), ⟨Sum.inl c, rfl⟩⟩
  have hyU : ∀ h c, y h c ∈ U₁ := by
    intro h c
    by_cases hh : h ∈ Set.range gr
    · obtain ⟨⟨i, r⟩, rfl⟩ := hh
      exact Set.mem_iUnion.mpr ⟨Sum.inl i, Or.inr ⟨(c, r), rfl⟩⟩
    · exact Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inl ⟨h, hh⟩), ⟨Sum.inr c, rfl⟩⟩
  have hξU : ∀ h ∈ Bw, ∀ c, ξ h c ∈ U₁ := fun h hh c =>
    Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr ⟨h, hh⟩), ⟨Sum.inl c, rfl⟩⟩
  have hηU : ∀ h ∈ Bw, ∀ c, η h c ∈ U₁ := fun h hh c =>
    Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr ⟨h, hh⟩), ⟨Sum.inr c, rfl⟩⟩
  have hcover : Set.range (allCoords x y ξ η) ⊆ U₁ ∪ U₃ := by
    rintro _ ⟨⟨h, (c | c) | (c | c)⟩, rfl⟩
    · exact Or.inl (hxU h c)
    · exact Or.inl (hyU h c)
    · by_cases hB : h ∈ Bw
      · exact Or.inl (hξU h hB c)
      · by_cases hh : h ∈ Set.range gr
        · obtain ⟨⟨i, r⟩, rfl⟩ := hh
          exact Or.inr (Set.mem_iUnion.mpr ⟨Sum.inl i, ⟨(r, Sum.inl c), rfl⟩⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨Sum.inr ⟨h, hh, hB⟩, ⟨Sum.inl c, rfl⟩⟩)
    · by_cases hB : h ∈ Bw
      · exact Or.inl (hηU h hB c)
      · by_cases hh : h ∈ Set.range gr
        · obtain ⟨⟨i, r⟩, rfl⟩ := hh
          exact Or.inr (Set.mem_iUnion.mpr ⟨Sum.inl i, ⟨(r, Sum.inr c), rfl⟩⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨Sum.inr ⟨h, hh, hB⟩, ⟨Sum.inr c, rfl⟩⟩)
  -- Entries in `E₁`.
  have hPE : ∀ i j, P i j ∈ E₁ := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun t => ?_) i
    · rw [hP, stackRows_castAdd]
      exact hKcE _ (hΦ i j)
    · rw [hP, stackRows_natAdd]
      exact hKcE _ (hGr t j)
  have hQE : ∀ i j, Q i j ∈ E₁ := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun t => ?_) i
    · rw [hQ, stackRows_castAdd]
      exact hKcE _ (hΦ' i j)
    · rw [hQ, stackRows_natAdd]
      exact hKcE _ (hGr' t j)
  have hvE : ∀ h i, (P *ᵥ x h) i ∈ E₁ := fun h =>
    mulVec_mem P (x h) hPE (fun c => hU₁E _ (hxU h c))
  have hwE : ∀ h j, (Q *ᵥ y h) j ∈ E₁ := fun h =>
    mulVec_mem Q (y h) hQE (fun c => hU₁E _ (hyU h c))
  have huE : ∀ h ∈ Bw, ∀ i, Fin.append (0 : Fin f → Ω) (A *ᵥ ξ h) i ∈ E₁ := fun h hh =>
    append_zero_mem _ (mulVec_mem A (ξ h) (fun i j => hKcE _ (hA i j))
      (fun c => hU₁E _ (hξU h hh c)))
  have htE : ∀ h ∈ Bw, ∀ j, Fin.append (0 : Fin g → Ω) (B *ᵥ η h) j ∈ E₁ := fun h hh =>
    append_zero_mem _ (mulVec_mem B (η h) (fun i j => hKcE _ (hB i j))
      (fun c => hU₁E _ (hηU h hh c)))
  let C : Fin q ⊕ {h : Fin q // h ∈ Bw} → Matrix (Fin (f + a)) (Fin (g + b)) Ω :=
    Sum.elim (fun h => G (Sum.inl h)) (fun h => d h.1)
  have hCE : ∀ c i j, C c i j ∈ E₁ := by
    rintro (h | ⟨h, hh⟩) i j
    · show vecMulVec (P *ᵥ x h) (Q *ᵥ y h) i j ∈ E₁
      rw [vecMulVec_apply]
      exact mul_mem (hvE h i) (hwE h j)
    · show ((vecMulVec (Fin.append 0 (A *ᵥ ξ h)) (Q *ᵥ y h) +
        vecMulVec (P *ᵥ x h) (Fin.append 0 (B *ᵥ η h)) :
          Matrix (Fin (f + a)) (Fin (g + b)) Ω)) i j ∈ E₁
      rw [Matrix.add_apply, vecMulVec_apply, vecMulVec_apply]
      exact add_mem (mul_mem (huE h hh i) (hwE h j)) (mul_mem (hvE h i) (htE h hh j))
  have hCspan : Submodule.span Ω (Set.range C) = Lsp := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨h | h, rfl⟩
      · exact Submodule.subset_span ⟨Sum.inl h, rfl⟩
      · exact Submodule.subset_span ⟨Sum.inr h.1, rfl⟩
    · refine hBw2.trans (sup_le ?_ ?_)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨h, rfl⟩
        exact Submodule.subset_span ⟨Sum.inl h, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨h, hh, rfl⟩
        exact Submodule.subset_span ⟨Sum.inr ⟨h, hh⟩, rfl⟩
  have hΨE : ∀ i t r' c', groupPsi P Q A B x y (σ i) t r' c' ∈ E₁ := by
    rintro i ⟨r, c | c⟩ r' c'
    · show vecMulVec (Fin.append 0 (fun t => A t c)) (Q *ᵥ y (σ i r)) r' c' ∈ E₁
      rw [vecMulVec_apply]
      exact mul_mem (append_zero_mem _ (fun t => hKcE _ (hA t c)) r') (hwE _ c')
    · show vecMulVec (P *ᵥ x (σ i r)) (Fin.append 0 (fun t => B t c)) r' c' ∈ E₁
      rw [vecMulVec_apply]
      exact mul_mem (hvE _ r') (append_zero_mem _ (fun t => hKcE _ (hB t c)) c')
  -- The conditions on the opposite coordinates of a group.
  have hT' : ∀ i, Algebra.trdeg E₁
      (IntermediateField.adjoin E₁ (Set.range (groupCoords ξ η (σ i)))) +
      ((finrank Ω ↥(T i ⊔ Lsp) - R₀ : ℕ) : Cardinal) ≤ (k * (N' + M') : ℕ) := by
    intro i
    have hz : ∑ t, groupCoords ξ η (σ i) t • groupPsi P Q A B x y (σ i) t ∈
        Submodule.span Ω (Set.range C) := by
      rw [sum_groupCoords_smul_groupPsi, hCspan]
      exact sum_mem fun r _ => Submodule.subset_span ⟨Sum.inr (σ i r), rfl⟩
    have := trdeg_add_le_of_mem_span E₁ C hCE (groupPsi P Q A B x y (σ i)) (hΨE i) _ hz
    rw [hCspan] at this
    simpa [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] using this
  -- The loss of the ordinary coordinates of a group.
  set ox : Fin m → ℕ := fun i => (ρx i * (f + k - ρx i) + (N - f) * k) +
    (ρy i * (g + k - ρy i) + (M - g) * k) with hox
  have hloss : ∀ i, Algebra.trdeg Kc (IntermediateField.adjoin Kc (R₁ (Sum.inl i))) ≤
      (ox i : Cardinal) := by
    intro i
    refine (trdeg_adjoin_union_le _ _).trans ?_
    rw [hox, Nat.cast_add]
    exact add_le_add (trdeg_adjoin_le_of_rank_mul Kc Φ hΦ hΦr _)
      (trdeg_adjoin_le_of_rank_mul Kc Φ' hΦ' hΦr' _)
  -- The chain of fields.
  have hcardAll : ((q * ((N + M) + (N' + M')) : ℕ) : Cardinal) ≤
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (allCoords x y ξ η))) := by
    have := card_le_trdeg_of_mem hind (IntermediateField.adjoin K (Set.range (allCoords x y ξ η)))
      (fun i => IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
    simpa [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] using this
  have h1 : Algebra.trdeg K (IntermediateField.adjoin K (Set.range (allCoords x y ξ η))) ≤
      Algebra.trdeg K (IntermediateField.adjoin K (U₁ ∪ U₃)) :=
    trdeg_adjoin_le_of_subset_adjoin (hcover.trans (IntermediateField.subset_adjoin K _))
  have h2 := trdeg_adjoin_le_trdeg_add Kc (U₁ ∪ U₃)
  have h3 := trdeg_adjoin_le_trdeg_add (K := Kc) E₁ (U₁ ∪ U₃)
  have h4 : Algebra.trdeg E₁ (IntermediateField.adjoin E₁ (U₁ ∪ U₃)) ≤
      Algebra.trdeg E₁ (IntermediateField.adjoin E₁ U₃) := by
    refine trdeg_adjoin_le_of_subset_adjoin ?_
    rintro z (hz | hz)
    · exact IntermediateField.algebraMap_mem _ (⟨z, hU₁E z hz⟩ : E₁)
    · exact IntermediateField.subset_adjoin _ _ hz
  have h5 : Algebra.trdeg Kc E₁ ≤ ∑ p, Algebra.trdeg Kc (IntermediateField.adjoin Kc (R₁ p)) :=
    trdeg_adjoin_iUnion_le_sum R₁
  have h6 : Algebra.trdeg E₁ (IntermediateField.adjoin E₁ U₃) ≤
      ∑ p, Algebra.trdeg E₁ (IntermediateField.adjoin E₁ (R₃ p)) :=
    trdeg_adjoin_iUnion_le_sum R₃
  -- The pieces of the first stage.
  set c₁ := Fintype.card {h : Fin q // h ∉ Set.range gr} with hc₁
  set c₃ := Fintype.card {h : Fin q // h ∉ Set.range gr ∧ h ∉ Bw} with hc₃
  have hrange : ∀ {ι : Type} [Fintype ι] (u : ι → Ω) (F : IntermediateField Kc Ω),
      Algebra.trdeg F (IntermediateField.adjoin F (Set.range u)) ≤ (Fintype.card ι : Cardinal) :=
    fun u F => (trdeg_adjoin_le_cardinalMk _).trans (cardinalMk_range_le_card u)
  have hrangeKc : ∀ {ι : Type} [Fintype ι] (u : ι → Ω),
      Algebra.trdeg Kc (IntermediateField.adjoin Kc (Set.range u)) ≤
        (Fintype.card ι : Cardinal) :=
    fun u => (trdeg_adjoin_le_cardinalMk _).trans (cardinalMk_range_le_card u)
  have hS1 : ∑ p, Algebra.trdeg Kc (IntermediateField.adjoin Kc (R₁ p)) ≤
      ((∑ i, ox i + c₁ * (N + M) + Bw.card * (N' + M') : ℕ) : Cardinal) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Nat.cast_add, Nat.cast_add, add_assoc]
    refine add_le_add ?_ (add_le_add ?_ ?_)
    · rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun i _ => hloss i
    · calc _ ≤ ∑ _h : {h : Fin q // h ∉ Set.range gr}, ((N + M : ℕ) : Cardinal) :=
            Finset.sum_le_sum fun h _ =>
              le_trans (hrangeKc (Sum.elim (x h.1) (y h.1))) (by simp [Fintype.card_sum])
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; rfl
    · calc _ ≤ ∑ _h : {h : Fin q // h ∈ Bw}, ((N' + M' : ℕ) : Cardinal) :=
            Finset.sum_le_sum fun h _ =>
              le_trans (hrangeKc (Sum.elim (ξ h.1) (η h.1))) (by simp [Fintype.card_sum])
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe]; push_cast; rfl
  -- The pieces of the second stage.
  set cond : Fin m → ℕ := fun i => finrank Ω ↥(T i ⊔ Lsp) - R₀ with hcond
  have hT'nat : ∀ i, ∃ t : ℕ, Algebra.trdeg E₁
      (IntermediateField.adjoin E₁ (Set.range (groupCoords ξ η (σ i)))) = t ∧
        t + cond i ≤ k * (N' + M') := by
    intro i
    obtain ⟨t, ht⟩ := exists_trdeg_eq_nat E₁ (groupCoords ξ η (σ i))
    refine ⟨t, ht, ?_⟩
    have := hT' i
    rw [ht] at this
    exact_mod_cast this
  have hS3 : ∑ p, Algebra.trdeg E₁ (IntermediateField.adjoin E₁ (R₃ p)) ≤
      ((∑ i, (k * (N' + M') - cond i) + c₃ * (N' + M') : ℕ) : Cardinal) := by
    rw [Fintype.sum_sum_type, Nat.cast_add]
    refine add_le_add ?_ ?_
    · rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨t, ht, htc⟩ := hT'nat i
      show Algebra.trdeg E₁ (IntermediateField.adjoin E₁ (Set.range (groupCoords ξ η (σ i)))) ≤ _
      rw [ht]
      exact_mod_cast (by omega : t ≤ k * (N' + M') - cond i)
    · calc _ ≤ ∑ _h : {h : Fin q // h ∉ Set.range gr ∧ h ∉ Bw}, ((N' + M' : ℕ) : Cardinal) :=
            Finset.sum_le_sum fun h _ =>
              le_trans (hrange (Sum.elim (ξ h.1) (η h.1)) E₁) (by simp [Fintype.card_sum])
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; rfl
  -- The inequality in natural numbers.
  have hmain : q * ((N + M) + (N' + M')) ≤ C₀ + ((∑ i, ox i + c₁ * (N + M) +
      Bw.card * (N' + M')) + (∑ i, (k * (N' + M') - cond i) + c₃ * (N' + M'))) := by
    have := hcardAll.trans (h1.trans (h2.trans (add_le_add hKc (h3.trans (add_le_add h5
      (h4.trans h6))))))
    have := this.trans (add_le_add le_rfl (add_le_add hS1 hS3))
    exact_mod_cast this
  -- The counts of indices.
  have hc₁ : c₁ + m * k = q := by
    rw [hc₁, Fintype.card_subtype_compl, Set.card_range_of_injective hgr, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  have hc₃ : c₃ + m * k + Bw.card ≤ q := by
    let φ : {h : Fin q // h ∉ Set.range gr ∧ h ∉ Bw} ⊕ ((Fin m × Fin k) ⊕ {h : Fin q // h ∈ Bw})
        → Fin q := Sum.elim (fun h => h.1) (Sum.elim gr (fun h => h.1))
    have hφ : Function.Injective φ := by
      rintro (⟨h, hh⟩ | p | ⟨h, hh⟩) (⟨h', hh'⟩ | p' | ⟨h', hh'⟩) e <;>
        simp only [φ, Sum.elim_inl, Sum.elim_inr] at e
      · exact congrArg Sum.inl (Subtype.ext e)
      · exact absurd ⟨p', e.symm⟩ hh.1
      · exact absurd (e ▸ hh') hh.2
      · exact absurd ⟨p, e⟩ hh'.1
      · rw [hgr e]
      · exact absurd (e ▸ hh') (hgrB p)
      · exact absurd (e ▸ hh) hh'.2
      · exact absurd (e.symm ▸ hh) (hgrB p')
      · exact congrArg (fun h => Sum.inr (Sum.inr h)) (Subtype.ext e)
    have := Fintype.card_le_of_injective φ hφ
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at this
    omega
  -- The losses and the conditions.
  set loss : Fin m → ℕ := fun i => (k - ρx i) * (f + (k - ρx i) - k) +
    (k - ρy i) * (g + (k - ρy i) - k) with hlossdef
  have hfN : f ≤ N := hΦr.trans (Matrix.rank_le_width Φ)
  have hgM : g ≤ M := hΦr'.trans (Matrix.rank_le_width Φ')
  have hρxf : ∀ i, ρx i ≤ f := fun i => Matrix.rank_le_height _
  have hρxk : ∀ i, ρx i ≤ k := fun i => Matrix.rank_le_width _
  have hρyg : ∀ i, ρy i ≤ g := fun i => Matrix.rank_le_height _
  have hρyk : ∀ i, ρy i ≤ k := fun i => Matrix.rank_le_width _
  have hoxloss : ∀ i, ox i + loss i = k * (N + M) := by
    intro i
    have e1 := loss_identity (hρxf i) (hρxk i) hfN
    have e2 := loss_identity (hρyg i) (hρyk i) hgM
    simp only [hox, hlossdef]
    rw [Nat.mul_add]
    omega
  have hcondle : ∀ i, cond i ≤ k * (N' + M') := by
    intro i
    obtain ⟨t, -, htc⟩ := hT'nat i
    omega
  have hsumO : ∑ i, ox i + ∑ i, loss i = m * (k * (N + M)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hoxloss i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsumC : ∑ i, (k * (N' + M') - cond i) + ∑ i, cond i = m * (k * (N' + M')) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hcondle i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have htotal : ∑ i, loss i + ∑ i, cond i ≤ C₀ := by
    have e1 : c₁ * (N + M) + m * (k * (N + M)) = q * (N + M) := by
      rw [← mul_assoc, ← Nat.add_mul, hc₁]
    have e2 : c₃ * (N' + M') + m * (k * (N' + M')) + Bw.card * (N' + M') ≤ q * (N' + M') := by
      rw [← mul_assoc, ← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ hc₃
    have e3 : q * ((N + M) + (N' + M')) = q * (N + M) + q * (N' + M') := Nat.mul_add _ _ _
    omega
  exact htotal

/-- The group bound of the joint span. Let `x_h, y_h, ξ_h, η_h`, `h < q`, be vectors whose
coordinates are algebraically independent over `K`. Let `P = (Φ; Gr)` and `Q = (Φ'; Gr')` with
`Φ` and `Φ'` of full row ranks `f` and `g`, and let `A` and `B` have full row ranks `a` and `b`.
Suppose that all their entries lie in an intermediate field `K_c` of transcendence degree at most
`C₀` over `K`. Let `R₀` be the dimension of the joint span of the pair products
`(P x_h)(Q y_h)ᵀ` and the shifted sums `(0, A ξ_h)(Q y_h)ᵀ + (P x_h)(0, B η_h)ᵀ`, and let
`lower` be at most the pair rank of the `P x_h` and `Q y_h`. Let `k > 0`, and suppose that every
group of `k` indices has independent projected vectors in both factors, and that the pair rank
after the quotient by the vectors of the group is at least `ρ`. Then
`⌊(q + lower - R₀) / k⌋ (k (a + b) + ρ - R₀ - ε_k) ≤ C₀`, where `ε_k` is the overlap penalty
`ProfileCheck.overlapPenalty k f g`.

Indeed, a basis of the joint span modulo the pair span uses at most `R₀ - lower` shifted sums.
The other indices contain `⌊(q + lower - R₀) / k⌋` disjoint groups of size `k`. The opposite
coordinates of a group satisfy at least `k (a + b) + ρ - R₀ - α β` linear conditions over the
field generated by the ordinary coordinates, the chart and the basis indices
(`group_le_finrank`, `trdeg_add_le_of_mem_span`), where `α` and `β` are the dimensions of the
intersections of the group spans with the images. The ordinary coordinates of the group lose
`α (f + α - k) + β (g + β - k)` degrees of freedom over `K_c` (`trdeg_adjoin_le_of_rank_mul`).
All coordinates together have full transcendence degree over `K`. -/
theorem groups_count (Kc : IntermediateField K Ω) {C₀ : ℕ} (hKc : Algebra.trdeg K Kc ≤ C₀)
    {q N M N' M' f a g b k ρ lower : ℕ} (x : Fin q → Fin N → Ω) (y : Fin q → Fin M → Ω)
    (ξ : Fin q → Fin N' → Ω) (η : Fin q → Fin M' → Ω)
    (hind : AlgebraicIndependent K (allCoords x y ξ η))
    (Φ : Matrix (Fin f) (Fin N) Ω) (Gr : Matrix (Fin a) (Fin N) Ω)
    (Φ' : Matrix (Fin g) (Fin M) Ω) (Gr' : Matrix (Fin b) (Fin M) Ω)
    (A : Matrix (Fin a) (Fin N') Ω) (B : Matrix (Fin b) (Fin M') Ω)
    (hΦ : ∀ i j, Φ i j ∈ Kc) (hGr : ∀ i j, Gr i j ∈ Kc) (hΦ' : ∀ i j, Φ' i j ∈ Kc)
    (hGr' : ∀ i j, Gr' i j ∈ Kc) (hA : ∀ i j, A i j ∈ Kc) (hB : ∀ i j, B i j ∈ Kc)
    (hΦr : f ≤ Φ.rank) (hΦr' : g ≤ Φ'.rank) (hAr : a ≤ A.rank) (hBr : b ≤ B.rank)
    (hlower : lower ≤ pairRank (fun h => stackRows Φ Gr *ᵥ x h) (fun h => stackRows Φ' Gr' *ᵥ y h))
    (hindep : ∀ σ : Fin k → Fin q, Function.Injective σ →
      Function.Injective (stackRows Φ Gr * groupMatrix x σ).mulVec ∧
      Function.Injective (stackRows Φ' Gr' * groupMatrix y σ).mulVec)
    (hρ : ∀ σ : Fin k → Fin q, Function.Injective σ → ∃ (m m' : ℕ)
      (Ak : Matrix (Fin m) (Fin (f + a)) Ω) (Bk : Matrix (Fin m') (Fin (g + b)) Ω),
      (∀ r, Ak *ᵥ (stackRows Φ Gr *ᵥ x (σ r)) = 0) ∧
      (∀ r, Bk *ᵥ (stackRows Φ' Gr' *ᵥ y (σ r)) = 0) ∧
      ρ ≤ pairRank (fun h => Ak *ᵥ (stackRows Φ Gr *ᵥ x h))
        (fun h => Bk *ᵥ (stackRows Φ' Gr' *ᵥ y h))) :
    (q + lower - finrank Ω (Submodule.span Ω (Set.range
        (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η)))) / k *
      (k * (a + b) + ρ - finrank Ω (Submodule.span Ω (Set.range
        (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η))) -
        ProfileCheck.overlapPenalty k f g) ≤ C₀ := by
  classical
  set P := stackRows Φ Gr with hP
  set Q := stackRows Φ' Gr' with hQ
  set G := shiftGens P Q A B x y ξ η with hG
  set Lsp := Submodule.span Ω (Set.range G) with hLspdef
  set R₀ := finrank Ω Lsp with hR₀
  set S := pairSpan (fun h => P *ᵥ x h) (fun h => Q *ᵥ y h) with hS
  set d : Fin q → Matrix (Fin (f + a)) (Fin (g + b)) Ω := fun h => G (Sum.inr h) with hd
  have hLsp : Lsp = S ⊔ Submodule.span Ω (Set.range d) := by
    have : Set.range G = Set.range (fun h => G (Sum.inl h)) ∪ Set.range d := by
      ext M
      constructor
      · rintro ⟨h | h, rfl⟩
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨h, rfl⟩
      · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
    rw [hLspdef, this, Submodule.span_union]
    rfl
  obtain ⟨Bw, hBw1, hBw2⟩ := exists_finset_sup_span S d
  rw [← hLsp] at hBw1 hBw2
  have hsR : finrank Ω S ≤ R₀ := Submodule.finrank_mono (hLsp ▸ le_sup_left)
  set m := (q + lower - R₀) / k with hm
  have hmk : m * k ≤ q + lower - R₀ := Nat.div_mul_le_self _ _
  have hBq : Bw.card ≤ q := by simpa using Finset.card_le_univ Bw
  have hlower' : lower ≤ finrank Ω S := hlower
  have hcount : m * k + Bw.card ≤ q := by omega
  -- The groups.
  have hcard : Fintype.card (Fin m × Fin k) ≤ Fintype.card {h : Fin q // h ∉ Bw} := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  set gr : Fin m × Fin k → Fin q := fun p => (e p).1 with hgrdef
  have hgr : Function.Injective gr := fun p p' h => e.injective (Subtype.ext h)
  have hgrB : ∀ p, gr p ∉ Bw := fun p => (e p).2
  set σ : Fin m → Fin k → Fin q := fun i r => gr (i, r) with hσdef
  have hσ : ∀ i, Function.Injective (σ i) := fun i r r' h => (Prod.mk.inj (hgr h)).2
  -- The per-group quantities.
  set T : Fin m → Submodule Ω (Matrix (Fin (f + a)) (Fin (g + b)) Ω) := fun i =>
    Submodule.span Ω (Set.range (groupPsi P Q A B x y (σ i))) with hTdef
  set ρx : Fin m → ℕ := fun i => (Φ * groupMatrix x (σ i)).rank with hρx
  set ρy : Fin m → ℕ := fun i => (Φ' * groupMatrix y (σ i)).rank with hρy
  have hgroup : ∀ i, k * a + k * b + ρ ≤ finrank Ω ↥(T i ⊔ Lsp) + (k - ρx i) * (k - ρy i) := by
    intro i
    obtain ⟨m₁, m₂, Ak, Bk, hAk, hBk, hρi⟩ := hρ (σ i) (hσ i)
    obtain ⟨hV, hW⟩ := hindep (σ i) (hσ i)
    exact group_le_finrank Φ Gr Φ' Gr' A B hAr hBr x y ξ η (σ i) hV hW Ak Bk hAk hBk hρi
  have htotal := chain_count Kc hKc x y ξ η hind Φ Gr Φ' Gr' A B hΦ hGr hΦ' hGr' hA hB hΦr hΦr'
    Bw hBw2 gr hgr hgrB
  have hρxf : ∀ i, ρx i ≤ f := fun i => Matrix.rank_le_height _
  have hρyg : ∀ i, ρy i ≤ g := fun i => Matrix.rank_le_height _
  -- Each group.
  have hgroup' : ∀ i, k * (a + b) + ρ - R₀ - ProfileCheck.overlapPenalty k f g ≤
      groupCond P Q A B x y ξ η (σ i) + (groupLoss Φ x (σ i) + groupLoss Φ' y (σ i)) := by
    intro i
    have hg := hgroup i
    have hpen := le_overlapPenalty_add (k := k) (f := f) (g := g) (α := k - ρx i)
      (β := k - ρy i) (by have := hρxf i; omega) (Nat.sub_le _ _) (by have := hρyg i; omega)
      (Nat.sub_le _ _)
    have hR : R₀ ≤ finrank Ω ↥(T i ⊔ Lsp) := Submodule.finrank_mono le_sup_right
    show k * (a + b) + ρ - R₀ - ProfileCheck.overlapPenalty k f g ≤
      (finrank Ω ↥(T i ⊔ Lsp) - R₀) + (groupLoss Φ x (σ i) + groupLoss Φ' y (σ i))
    simp only [groupLoss]
    rw [Nat.mul_add]
    generalize (k - ρx i) * (k - ρy i) = αβ at hg hpen
    generalize (k - ρx i) * (f + (k - ρx i) - k) = lx at hpen ⊢
    generalize (k - ρy i) * (g + (k - ρy i) - k) = ly at hpen ⊢
    omega
  calc m * (k * (a + b) + ρ - R₀ - ProfileCheck.overlapPenalty k f g)
      = ∑ _i : Fin m, (k * (a + b) + ρ - R₀ - ProfileCheck.overlapPenalty k f g) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ i, (groupCond P Q A B x y ξ η (σ i) + (groupLoss Φ x (σ i) + groupLoss Φ' y (σ i))) :=
        Finset.sum_le_sum fun i _ => hgroup' i
    _ = ∑ i, (groupLoss Φ x (σ i) + groupLoss Φ' y (σ i)) +
        ∑ i, groupCond P Q A B x y ξ η (σ i) := by rw [Finset.sum_add_distrib, add_comm]
    _ ≤ C₀ := htotal
end Groups

end OpenTanuki.Additivity.ExplicitPair.StripBound
