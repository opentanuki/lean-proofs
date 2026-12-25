import OpenTanuki.Additivity.ExplicitPair.StripBounds.PairTest
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Strip bounds: soundness of the shifted pair test

In the quotient boxes of a strip comparison, the factor of the retained mode keeps its shift, and
the pair bounds involving that mode are shifted pair tests. The projected factors there have the
form `v_h = x_h + U ξ_h`, paired with `w_h = y_h + V η_h`. Here `x_h ∈ L^a`, `ξ_h ∈ L^m`,
`y_h ∈ L^b` and `η_h ∈ L^e`, `h < q`, have coordinates that are together algebraically
independent over a subfield `K`. The matrix `U` has size `a × m` and rank at most `t`, and `V`
has size `b × e`. The shifted pair test `shifted a b t m e Δ` of `ProfileChecks/PairTests.lean`
uses the raw dimensions `D s := s (a + b - s) + s e + k (m + s - k)`, with `k := min(s, t)`. This
module proves that it is at most the pair rank of the `v_h` and `w_h`, when `Δ` bounds the
transcendence degree of the entries of `U` and `V` over `K` (`shifted_le_pairRank`).

The proof applies `pairTest_le_pairRank_of_raw`, and its raw bound comes from pullbacks. Let `G`
be an annihilator of rank `s`. Its pullback along the projections `[1 | U]` and `[1 | V]` has the
blocks `G`, `G V`, `Uᵀ G` and `Uᵀ G V`, and annihilates the generic raw pairs
`((x_h, ξ_h), (y_h, η_h))`. The pullback has rank `s`, with a nonzero `s × s` minor inside `G`.
So its entries are determined by the pivot rows and columns of `G`, by `s` rows of `G V` and by
`s` columns of `Uᵀ G`, a matrix of rank at most `k`. Hence they have transcendence degree at most
`D s` over `K` (`trdeg_adjoin_shift_le`). Each raw pair satisfies a nontrivial bilinear equation
over the field of these entries, so the entries lose `q` degrees of freedom over the field of the
raw vectors (`trdeg_adjoin_add_le_of_bilinear`). The budget condition holds because the raw
vectors are recovered from the `v_h`, `w_h`, `ξ_h` and `η_h` (`le_trdeg_pairCoords_add_of_shift`).

Consequently, the pair bounds `bottomPair` that involve the retained mode are lower bounds for
pair ranks of shifted factors of this form (`bottomPair_le_pairRank_left`,
`bottomPair_le_pairRank_right`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki OpenTanuki.Additivity.ExplicitPair.ProfileCheck

universe u

/-! ## Bilinear equations over arbitrary index sets -/

/-- One bilinear equation lowers the transcendence degree of a pair by one, for vectors indexed by
arbitrary finite sets. Let `E → Ω` be fields and let `B ≠ 0` be a matrix over `Ω` with rows
indexed by `ι`, columns indexed by `κ` and entries from `E`. If `x ∈ Ω^ι` and `y ∈ Ω^κ` satisfy
`xᵀ B y = 0`, then their coordinates generate a field of transcendence degree at most
`|ι| + |κ| - 1` over `E`. -/
theorem trdeg_adjoin_pair_le_of_fintype {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ Ω)
    (hBE : ∀ i j, B i j ∈ Set.range (algebraMap E Ω)) (hB : B ≠ 0) (x : ι → Ω) (y : κ → Ω)
    (hxy : x ⬝ᵥ (B *ᵥ y) = 0) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range (Sum.elim x y))) ≤
      (Fintype.card ι + Fintype.card κ - 1 : ℕ) := by
  classical
  let eι := Fintype.equivFin ι
  let eκ := Fintype.equivFin κ
  have hB' : B.submatrix eι.symm eκ.symm ≠ 0 := by
    intro h0
    apply hB
    ext i j
    have := congrFun (congrFun h0 (eι i)) (eκ j)
    simpa using this
  have hxy' : (x ∘ eι.symm) ⬝ᵥ (B.submatrix eι.symm eκ.symm *ᵥ (y ∘ eκ.symm)) = 0 := by
    rw [← hxy]
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
    rw [Equiv.sum_comp eι.symm (fun i => x i * ∑ j : Fin _, B i (eκ.symm j) * y (eκ.symm j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Equiv.sum_comp eκ.symm (fun j => B i j * y j)]
  have h := trdeg_adjoin_pair_le (E := E) (B.submatrix eι.symm eκ.symm) (fun i j => hBE _ _) hB'
    (x ∘ eι.symm) (y ∘ eκ.symm) hxy'
  have hrange : Set.range (Sum.elim (x ∘ eι.symm) (y ∘ eκ.symm)) = Set.range (Sum.elim x y) := by
    rw [← Sum.elim_comp_map]
    exact Function.Surjective.range_comp
      (Sum.map_surjective.2 ⟨eι.symm.surjective, eκ.symm.surjective⟩) _
  rw [hrange] at h
  exact h

/-- Bilinear equations on generic pairs. Let `K → Ω` be fields, and let `X_h ∈ Ω^ι` and
`Y_h ∈ Ω^κ`, `h < q`, have coordinates that are algebraically independent over `K`; write `E` for
the field they generate. Let `B ≠ 0` be a matrix over `Ω` with `X_hᵀ B Y_h = 0` for every `h`.
Then the transcendence degree of the entries of `B` over `E`, plus `q`, is at most their
transcendence degree over `K`. Indeed, over `K(B)` each pair `(X_h, Y_h)` satisfies a nontrivial
bilinear equation, so it contributes at most `|ι| + |κ| - 1`. -/
theorem trdeg_adjoin_add_le_of_bilinear {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {q : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Fin q → ι → Ω) (Y : Fin q → κ → Ω)
    (hind : AlgebraicIndependent K fun c : Fin q × (ι ⊕ κ) => Sum.elim (X c.1) (Y c.1) c.2)
    (B : Matrix ι κ Ω) (hB : B ≠ 0) (hXY : ∀ h, X h ⬝ᵥ (B *ᵥ Y h) = 0) :
    Algebra.trdeg (IntermediateField.adjoin K
        (Set.range fun c : Fin q × (ι ⊕ κ) => Sum.elim (X c.1) (Y c.1) c.2))
      (IntermediateField.adjoin (IntermediateField.adjoin K
        (Set.range fun c : Fin q × (ι ⊕ κ) => Sum.elim (X c.1) (Y c.1) c.2))
        (Set.range fun p : ι × κ => B p.1 p.2)) + q ≤
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun p : ι × κ => B p.1 p.2)) := by
  classical
  set Xs := Set.range fun c : Fin q × (ι ⊕ κ) => Sum.elim (X c.1) (Y c.1) c.2 with hXs
  set Bs := Set.range fun p : ι × κ => B p.1 p.2 with hBs
  set E := IntermediateField.adjoin K Xs with hE
  set E₀ := IntermediateField.adjoin K Bs with hE₀
  have hX : Xs = ⋃ h, Set.range (Sum.elim (X h) (Y h)) := by
    ext z
    simp only [hXs, Set.mem_range, Set.mem_iUnion, Prod.exists]
  have hpair : ∀ h, Algebra.trdeg E₀
      (IntermediateField.adjoin E₀ (Set.range (Sum.elim (X h) (Y h)))) ≤
        (Fintype.card ι + Fintype.card κ - 1 : ℕ) :=
    fun h => trdeg_adjoin_pair_le_of_fintype B
      (fun i j => ⟨⟨B i j, IntermediateField.subset_adjoin K _ ⟨(i, j), rfl⟩⟩, rfl⟩) hB
      (X h) (Y h) (hXY h)
  have hE₀X : Algebra.trdeg E₀ (IntermediateField.adjoin E₀ Xs) ≤
      (q * (Fintype.card ι + Fintype.card κ - 1) : ℕ) := by
    rw [hX]
    refine (trdeg_adjoin_iUnion_le_sum _).trans ?_
    calc ∑ h, Algebra.trdeg E₀ (IntermediateField.adjoin E₀ (Set.range (Sum.elim (X h) (Y h))))
        ≤ ∑ _h : Fin q, ((Fintype.card ι + Fintype.card κ - 1 : ℕ) : Cardinal) :=
          Finset.sum_le_sum fun h _ => hpair h
      _ = (q * (Fintype.card ι + Fintype.card κ - 1) : ℕ) := by simp
  have hup : Algebra.trdeg K (IntermediateField.adjoin K (Xs ∪ Bs)) ≤
      Algebra.trdeg K E₀ + (q * (Fintype.card ι + Fintype.card κ - 1) : ℕ) := by
    refine (trdeg_adjoin_le_trdeg_add E₀ (Xs ∪ Bs)).trans (add_le_add le_rfl ?_)
    refine (trdeg_adjoin_le_of_subset_adjoin ?_).trans hE₀X
    rintro z (hz | ⟨c, rfl⟩)
    · exact IntermediateField.subset_adjoin E₀ _ hz
    · exact IntermediateField.algebraMap_mem _
        (⟨B c.1 c.2, IntermediateField.subset_adjoin K _ ⟨c, rfl⟩⟩ : E₀)
  have hlow : Algebra.trdeg K E + Algebra.trdeg E (IntermediateField.adjoin E Bs) ≤
      Algebra.trdeg K (IntermediateField.adjoin K (Xs ∪ Bs)) := by
    have : FaithfulSMul K E :=
      (faithfulSMul_iff_algebraMap_injective K E).mpr (algebraMap K E).injective
    have : FaithfulSMul E (IntermediateField.adjoin E Bs) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr
        (algebraMap E (IntermediateField.adjoin E Bs)).injective
    rw [trdeg_add_eq K E (A := IntermediateField.adjoin E Bs)]
    have hle : (IntermediateField.adjoin E Bs).restrictScalars K ≤
        IntermediateField.adjoin K (Xs ∪ Bs) :=
      (IntermediateField.adjoin_adjoin_left K Xs Bs).le
    exact trdeg_le_of_injective (IntermediateField.inclusion hle)
      (IntermediateField.inclusion_injective hle)
  have hEX : ((q * (Fintype.card ι + Fintype.card κ) : ℕ) : Cardinal) ≤ Algebra.trdeg K E := by
    have := card_le_trdeg_of_mem hind E (fun c => IntermediateField.subset_adjoin K _ ⟨c, rfl⟩)
    simpa [Fintype.card_prod, Fintype.card_sum] using this
  obtain ⟨t₀, ht₀⟩ := Cardinal.lt_aleph0.mp
    (trdeg_adjoin_range_lt_aleph0 (F := K) (Ω := Ω) fun p : ι × κ => B p.1 p.2)
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.mp
    (trdeg_adjoin_range_lt_aleph0 (F := E) (Ω := Ω) fun p : ι × κ => B p.1 p.2)
  have hne : 1 ≤ Fintype.card ι := by
    obtain ⟨i, j, hij⟩ : ∃ i j, B i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hB (Matrix.ext h)
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  have hall := (add_le_add hEX le_rfl).trans (hlow.trans hup)
  rw [← hBs] at ht₀ ht
  rw [ht, ht₀] at hall
  rw [ht, ht₀]
  norm_cast at hall ⊢
  have e1 : q * (Fintype.card ι + Fintype.card κ) =
      q * (Fintype.card ι + Fintype.card κ - 1) + q := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  omega

/-! ## Pullbacks along shifted projections -/

/-- The entries of the pullback of a matrix `G` along the shifted projections `[1 | U]` and
`[1 | V]` have bounded transcendence degree. Let `G` be an `a × b` matrix of rank `s`, let `U` be
an `a × m` matrix of rank at most `t`, and let `V` be a `b × e` matrix, all over `Ω`. The
pullback `[1 | U]ᵀ G [1 | V]` has the blocks `G`, `G V`, `Uᵀ G` and `Uᵀ G V`. Its entries
generate a field of transcendence degree at most `s (a + b - s) + s e + k (m + s - k)` over any
subfield `K`, where `k := min(s, t)`. Indeed, the pullback has rank `s` with a nonzero `s × s`
minor inside `G`, so its entries are determined by the pivot rows and columns of `G`, by `s` rows
of `G V`, and by `s` columns of `Uᵀ G`, which form a matrix of rank at most `k`. -/
theorem trdeg_adjoin_shift_le {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {a b m e t : ℕ}
    (G : Matrix (Fin a) (Fin b) Ω) (U : Matrix (Fin a) (Fin m) Ω) (hU : U.rank ≤ t)
    (V : Matrix (Fin b) (Fin e) Ω) :
    Algebra.trdeg K (IntermediateField.adjoin K
      (Set.range fun p : (Fin a ⊕ Fin m) × (Fin b ⊕ Fin e) =>
        ((Matrix.fromCols 1 U)ᵀ * G * Matrix.fromCols 1 V) p.1 p.2)) ≤
      (G.rank * (a + b - G.rank) + G.rank * e +
        min G.rank t * (m + G.rank - min G.rank t) : ℕ) := by
  classical
  set s := G.rank with hs
  obtain ⟨r, c, hdet⟩ := exists_submatrix_det_ne_zero_of_le_rank G (le_refl s)
  have hr : Function.Injective r := by
    intro i i' hii'
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne (by ext k; simp [hii']))
  have hc : Function.Injective c := by
    intro j j' hjj'
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne (by intro k; simp [hjj']))
  set B := (Matrix.fromCols (1 : Matrix (Fin a) (Fin a) Ω) U)ᵀ * G *
    Matrix.fromCols (1 : Matrix (Fin b) (Fin b) Ω) V with hBdef
  have hBblocks : B = Matrix.fromBlocks G (G * V) (Uᵀ * G) (Uᵀ * G * V) := by
    rw [hBdef, Matrix.transpose_fromCols, Matrix.transpose_one, Matrix.fromRows_mul,
      Matrix.one_mul, Matrix.fromRows_mul_fromCols, Matrix.mul_one, Matrix.mul_one]
  have hB11 : ∀ i j, B (Sum.inl i) (Sum.inl j) = G i j := fun i j => by
    rw [hBblocks, Matrix.fromBlocks_apply₁₁]
  have hB12 : ∀ i j, B (Sum.inl i) (Sum.inr j) = (G * V) i j := fun i j => by
    rw [hBblocks, Matrix.fromBlocks_apply₁₂]
  have hB21 : ∀ i j, B (Sum.inr i) (Sum.inl j) = (Uᵀ * G) i j := fun i j => by
    rw [hBblocks, Matrix.fromBlocks_apply₂₁]
  -- Reindex to `Fin` and use the pivot structure.
  let eR : Fin a ⊕ Fin m ≃ Fin (a + m) := finSumFinEquiv
  let eC : Fin b ⊕ Fin e ≃ Fin (b + e) := finSumFinEquiv
  let A : Matrix (Fin (a + m)) (Fin (b + e)) Ω := B.submatrix eR.symm eC.symm
  have hAminor : A.submatrix (eR ∘ Sum.inl ∘ r) (eC ∘ Sum.inl ∘ c) = G.submatrix r c := by
    ext i j
    simp [A, hB11]
  have hBrank : B.rank ≤ s :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hArank : A.rank = s := by
    refine le_antisymm ((Matrix.rank_submatrix_le B _ _).trans hBrank) ?_
    have h1 := Matrix.rank_of_det_ne_zero hdet
    rw [Fintype.card_fin] at h1
    rw [← hAminor] at h1
    exact h1 ▸ Matrix.rank_submatrix_le A _ _
  have hdetA : (A.submatrix (eR ∘ Sum.inl ∘ r) (eC ∘ Sum.inl ∘ c)).det ≠ 0 := by
    rw [hAminor]
    exact hdet
  set T₁ : Set Ω := Set.range fun p : {p : Fin a × Fin b // p.1 ∈ Set.range r ∨
    p.2 ∈ Set.range c} => G p.1.1 p.1.2 with hT₁
  set T₂ : Set Ω := Set.range fun p : Fin s × Fin e => (G * V) (r p.1) p.2 with hT₂
  set T₃ : Set Ω := Set.range fun p : Fin m × Fin s => (Uᵀ * G) p.1 (c p.2) with hT₃
  set F := IntermediateField.adjoin K (T₁ ∪ T₂ ∪ T₃) with hF
  have hmemA : ∀ α β, A α β ∈ F := by
    refine entry_mem_of_pivots A hArank hdetA (fun α β h => ?_)
    obtain ⟨α', rfl⟩ := eR.surjective α
    obtain ⟨β', rfl⟩ := eC.surjective β
    have hAapp : A (eR α') (eC β') = B α' β' := by simp [A]
    rw [hAapp]
    rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hα : α' = Sum.inl (r k) := eR.injective hk.symm
      subst hα
      rcases β' with j | j
      · rw [hB11]
        exact IntermediateField.subset_adjoin K _
          (Or.inl (Or.inl ⟨⟨(r k, j), Or.inl ⟨k, rfl⟩⟩, rfl⟩))
      · rw [hB12]
        exact IntermediateField.subset_adjoin K _ (Or.inl (Or.inr ⟨(k, j), rfl⟩))
    · have hβ : β' = Sum.inl (c k) := eC.injective hk.symm
      subst hβ
      rcases α' with i | i
      · rw [hB11]
        exact IntermediateField.subset_adjoin K _
          (Or.inl (Or.inl ⟨⟨(i, c k), Or.inr ⟨k, rfl⟩⟩, rfl⟩))
      · rw [hB21]
        exact IntermediateField.subset_adjoin K _ (Or.inr ⟨(i, k), rfl⟩)
  have hsub : (Set.range fun p : (Fin a ⊕ Fin m) × (Fin b ⊕ Fin e) => B p.1 p.2) ⊆ F := by
    rintro _ ⟨⟨α, β⟩, rfl⟩
    have := hmemA (eR α) (eC β)
    simpa [A] using this
  -- The three counts.
  have hcardR : (Finset.univ.image r).card = s := by
    rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
  have hcardC : (Finset.univ.image c).card = s := by
    rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
  have hsa : s ≤ a := G.rank_le_height
  have hsb : s ≤ b := G.rank_le_width
  have hT₁card : Fintype.card {p : Fin a × Fin b // p.1 ∈ Set.range r ∨ p.2 ∈ Set.range c} =
      s * (a + b - s) := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun p : Fin a × Fin b =>
        p.1 ∈ Set.range r ∨ p.2 ∈ Set.range c) = Finset.univ.filter fun p : Fin a × Fin b =>
          p.1 ∈ Finset.univ.image r ∨ p.2 ∈ Finset.univ.image c := by
      ext p
      simp
    rw [hfilt]
    have hcompl : (Finset.univ.filter fun p : Fin a × Fin b =>
        ¬(p.1 ∈ Finset.univ.image r ∨ p.2 ∈ Finset.univ.image c)) =
        (Finset.univ.image r)ᶜ ×ˢ (Finset.univ.image c)ᶜ := by
      ext ⟨i, j⟩
      simp [not_or]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin a × Fin b)))
      (fun p => p.1 ∈ Finset.univ.image r ∨ p.2 ∈ Finset.univ.image c)
    rw [hcompl, Finset.card_product, Finset.card_compl, Finset.card_compl, hcardR, hcardC,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsplit
    zify [hsa, hsb, show s ≤ a + b by omega] at hsplit ⊢
    linarith
  have h₁ : Algebra.trdeg K (IntermediateField.adjoin K T₁) ≤ (s * (a + b - s) : ℕ) := by
    refine (trdeg_adjoin_le_cardinalMk _).trans ((cardinalMk_range_le_card _).trans ?_)
    rw [hT₁card]
  have h₂ : Algebra.trdeg K (IntermediateField.adjoin K T₂) ≤ (s * e : ℕ) := by
    refine (trdeg_adjoin_le_cardinalMk _).trans ((cardinalMk_range_le_card _).trans ?_)
    simp
  set k := min s t with hk
  let N : Matrix (Fin m) (Fin s) Ω := Matrix.of fun i l => (Uᵀ * G) i (c l)
  have hNrank : N.rank ≤ min k m := by
    have h1 : N.rank ≤ (Uᵀ * G).rank := Matrix.rank_submatrix_le (Uᵀ * G) id c
    have h2 : (Uᵀ * G).rank ≤ U.rank := by
      rw [← Matrix.rank_transpose U]
      exact Matrix.rank_mul_le_left _ _
    have h3 : N.rank ≤ s := by
      have := N.rank_le_card_width
      rwa [Fintype.card_fin] at this
    have h4 : N.rank ≤ m := by
      have := N.rank_le_card_height
      rwa [Fintype.card_fin] at this
    omega
  have h₃ : Algebra.trdeg K (IntermediateField.adjoin K T₃) ≤ (k * (m + s - k) : ℕ) := by
    have hT₃N : T₃ = Set.range fun p : Fin m × Fin s => N p.1 p.2 := rfl
    rw [hT₃N]
    refine (trdeg_adjoin_matrix_entries_le N hNrank (min_le_right _ _)
      ((min_le_left _ _).trans (min_le_left _ _))).trans ?_
    have hks : k ≤ s := min_le_left _ _
    norm_cast
    rcases le_total k m with hkm | hkm
    · rw [min_eq_left hkm]
    · rw [min_eq_right hkm]
      zify [hkm, hks, show m ≤ m + s by omega, show k ≤ m + s by omega,
        show m ≤ m + s - m + m by omega]
      nlinarith
  calc Algebra.trdeg K (IntermediateField.adjoin K
        (Set.range fun p : (Fin a ⊕ Fin m) × (Fin b ⊕ Fin e) => B p.1 p.2))
      ≤ Algebra.trdeg K F := trdeg_adjoin_le_of_subset_adjoin hsub
    _ ≤ Algebra.trdeg K (IntermediateField.adjoin K (T₁ ∪ T₂)) +
          Algebra.trdeg K (IntermediateField.adjoin K T₃) := trdeg_adjoin_union_le _ _
    _ ≤ (Algebra.trdeg K (IntermediateField.adjoin K T₁) +
          Algebra.trdeg K (IntermediateField.adjoin K T₂)) +
          Algebra.trdeg K (IntermediateField.adjoin K T₃) :=
        add_le_add (trdeg_adjoin_union_le _ _) le_rfl
    _ ≤ ((s * (a + b - s) : ℕ) + (s * e : ℕ)) + (k * (m + s - k) : ℕ) :=
        add_le_add (add_le_add h₁ h₂) h₃
    _ = (s * (a + b - s) + s * e + k * (m + s - k) : ℕ) := by push_cast; ring

/-! ## Shifted pairs -/

section Shift

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {q a b m e : ℕ}

/-- The raw bound for shifted pairs. Let `K → L → Ω` be fields. Let `x_h ∈ L^a`, `ξ_h ∈ L^m`,
`y_h ∈ L^b` and `η_h ∈ L^e`, `h < q`, have coordinates that are together algebraically independent
over `K`. Let `U` be an `a × m` matrix over `L` of rank at most `t`, and `V` a `b × e` matrix over
`L`. Put `v_h := x_h + U ξ_h` and `w_h := y_h + V η_h`. Let `G ≠ 0` be an `a × b` matrix over `Ω`
of rank `s` with `v_hᵀ G w_h = 0` for every `h`. Then
`trdeg_L L(G) + q ≤ s (a + b - s) + s e + k (m + s - k)` with `k := min(s, t)`.

Indeed, the pullback `[1 | U]ᵀ G [1 | V]` is a nonzero matrix whose bilinear form vanishes on the
generic raw pairs `((x_h, ξ_h), (y_h, η_h))`, so `trdeg_adjoin_add_le_of_bilinear` and
`trdeg_adjoin_shift_le` bound its entries, which include those of `G`. -/
theorem trdeg_add_le_of_shift {Ω : Type*} [Field Ω] [Algebra L Ω] [Algebra K Ω]
    [IsScalarTower K L Ω] {t : ℕ} (x : Fin q → Fin a → L) (ξ : Fin q → Fin m → L)
    (y : Fin q → Fin b → L) (η : Fin q → Fin e → L)
    (hind : AlgebraicIndependent K fun c : Fin q × ((Fin a ⊕ Fin m) ⊕ (Fin b ⊕ Fin e)) =>
      Sum.elim (Sum.elim (x c.1) (ξ c.1)) (Sum.elim (y c.1) (η c.1)) c.2)
    (U : Matrix (Fin a) (Fin m) L) (hU : U.rank ≤ t) (V : Matrix (Fin b) (Fin e) L)
    (G : Matrix (Fin a) (Fin b) Ω) (hG : G ≠ 0)
    (hGvw : ∀ h, (fun i => algebraMap L Ω ((x h + U *ᵥ ξ h) i)) ⬝ᵥ
      (G *ᵥ fun j => algebraMap L Ω ((y h + V *ᵥ η h) j)) = 0) :
    Algebra.trdeg L (IntermediateField.adjoin L (Set.range fun p : Fin a × Fin b => G p.1 p.2)) +
      q ≤ (G.rank * (a + b - G.rank) + G.rank * e +
        min G.rank t * (m + G.rank - min G.rank t) : ℕ) := by
  classical
  set φ := algebraMap L Ω with hφ
  let UΩ := U.map φ
  let VΩ := V.map φ
  have hUΩ : UΩ.rank ≤ t := by
    rw [rank_map_of_field]
    exact hU
  let X : Fin q → (Fin a ⊕ Fin m) → Ω := fun h => Sum.elim (fun i => φ (x h i)) fun i => φ (ξ h i)
  let Y : Fin q → (Fin b ⊕ Fin e) → Ω := fun h => Sum.elim (fun j => φ (y h j)) fun j => φ (η h j)
  let P := Matrix.fromCols (1 : Matrix (Fin a) (Fin a) Ω) UΩ
  let Q := Matrix.fromCols (1 : Matrix (Fin b) (Fin b) Ω) VΩ
  let B := Pᵀ * G * Q
  have hPX : ∀ h, P *ᵥ X h = fun i => φ ((x h + U *ᵥ ξ h) i) := by
    intro h
    simp only [P, X, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec]
    ext i
    simp [UΩ, Matrix.mulVec, dotProduct, map_sum]
  have hQY : ∀ h, Q *ᵥ Y h = fun j => φ ((y h + V *ᵥ η h) j) := by
    intro h
    simp only [Q, Y, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec]
    ext j
    simp [VΩ, Matrix.mulVec, dotProduct, map_sum]
  have hXY : ∀ h, X h ⬝ᵥ (B *ᵥ Y h) = 0 := by
    intro h
    calc X h ⬝ᵥ (B *ᵥ Y h) = (P *ᵥ X h) ⬝ᵥ (G *ᵥ (Q *ᵥ Y h)) := by
          simp only [B, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = 0 := by
          rw [hPX, hQY]
          exact hGvw h
  have hB11 : ∀ i j, B (Sum.inl i) (Sum.inl j) = G i j := fun i j => by
    have : B = Matrix.fromBlocks G (G * VΩ) (UΩᵀ * G) (UΩᵀ * G * VΩ) := by
      simp only [B, P, Q]
      rw [Matrix.transpose_fromCols, Matrix.transpose_one, Matrix.fromRows_mul, Matrix.one_mul,
        Matrix.fromRows_mul_fromCols, Matrix.mul_one, Matrix.mul_one]
    rw [this, Matrix.fromBlocks_apply₁₁]
  have hBne : B ≠ 0 := by
    intro h0
    apply hG
    ext i j
    rw [← hB11]
    exact congrFun (congrFun h0 (Sum.inl i)) (Sum.inl j)
  have hindΩ : AlgebraicIndependent K
      fun c : Fin q × ((Fin a ⊕ Fin m) ⊕ (Fin b ⊕ Fin e)) => Sum.elim (X c.1) (Y c.1) c.2 := by
    have := hind.map' (f := IsScalarTower.toAlgHom K L Ω) (algebraMap L Ω).injective
    convert this using 1
    funext c
    rcases c with ⟨h, (i | i) | (j | j)⟩ <;> rfl
  have hcount := trdeg_adjoin_add_le_of_bilinear X Y hindΩ B hBne hXY
  have hshape := trdeg_adjoin_shift_le (K := K) G UΩ hUΩ VΩ
  have hGB : Algebra.trdeg L (IntermediateField.adjoin L
        (Set.range fun p : Fin a × Fin b => G p.1 p.2)) ≤
      Algebra.trdeg L (IntermediateField.adjoin L
        (Set.range fun p : (Fin a ⊕ Fin m) × (Fin b ⊕ Fin e) => B p.1 p.2)) := by
    refine trdeg_adjoin_le_of_subset_adjoin ?_
    rintro _ ⟨p, rfl⟩
    exact IntermediateField.subset_adjoin L _ ⟨(Sum.inl p.1, Sum.inl p.2), hB11 p.1 p.2⟩
  set E := IntermediateField.adjoin K
    (Set.range fun c : Fin q × ((Fin a ⊕ Fin m) ⊕ (Fin b ⊕ Fin e)) => Sum.elim (X c.1) (Y c.1) c.2)
  have hEsub : ∀ z ∈ E, z ∈ Set.range φ := by
    have hle : E ≤ (IsScalarTower.toAlgHom K L Ω).fieldRange := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨h, (i | i) | (j | j)⟩, rfl⟩
      · exact AlgHom.mem_fieldRange.mpr ⟨x h i, rfl⟩
      · exact AlgHom.mem_fieldRange.mpr ⟨ξ h i, rfl⟩
      · exact AlgHom.mem_fieldRange.mpr ⟨y h j, rfl⟩
      · exact AlgHom.mem_fieldRange.mpr ⟨η h j, rfl⟩
    intro z hz
    obtain ⟨u, hu⟩ := AlgHom.mem_fieldRange.mp (hle hz)
    exact ⟨u, hu⟩
  have hbase := trdeg_adjoin_le_of_le_range E hEsub
    (Set.range fun p : (Fin a ⊕ Fin m) × (Fin b ⊕ Fin e) => B p.1 p.2)
  exact (add_le_add (hGB.trans hbase) le_rfl).trans (hcount.trans hshape)

/-- The transcendence degree of shifted pairs. With the generic raw vectors and the matrices `U`
and `V` of `trdeg_add_le_of_shift`, let `E` be the field generated over `K` by the entries of `U`
and `V`, and suppose that it has transcendence degree at most `Δ` over `K`. Then the coordinates of
the `v_h = x_h + U ξ_h` and `w_h = y_h + V η_h` have transcendence degree at least
`q (a + b) - Δ` over `E`. Indeed, the raw vectors are recovered over `E` from the `v_h`, `w_h`,
`ξ_h` and `η_h`. -/
theorem le_trdeg_pairCoords_add_of_shift (x : Fin q → Fin a → L) (ξ : Fin q → Fin m → L)
    (y : Fin q → Fin b → L) (η : Fin q → Fin e → L)
    (hind : AlgebraicIndependent K fun c : Fin q × ((Fin a ⊕ Fin m) ⊕ (Fin b ⊕ Fin e)) =>
      Sum.elim (Sum.elim (x c.1) (ξ c.1)) (Sum.elim (y c.1) (η c.1)) c.2)
    (U : Matrix (Fin a) (Fin m) L) (V : Matrix (Fin b) (Fin e) L) (Δ : ℕ)
    (hΔ : Algebra.trdeg K (IntermediateField.adjoin K
      (Set.range (fun c : Fin a × Fin m => U c.1 c.2) ∪
        Set.range (fun c : Fin b × Fin e => V c.1 c.2))) ≤ Δ) :
    ((q * (a + b) : ℕ) : Cardinal) ≤
      Algebra.trdeg (IntermediateField.adjoin K
          (Set.range (fun c : Fin a × Fin m => U c.1 c.2) ∪
            Set.range (fun c : Fin b × Fin e => V c.1 c.2)))
        (IntermediateField.adjoin (IntermediateField.adjoin K
          (Set.range (fun c : Fin a × Fin m => U c.1 c.2) ∪
            Set.range (fun c : Fin b × Fin e => V c.1 c.2)))
          (pairCoords (fun h => x h + U *ᵥ ξ h) (fun h => y h + V *ᵥ η h))) + Δ := by
  classical
  set E := IntermediateField.adjoin K
    (Set.range (fun c : Fin a × Fin m => U c.1 c.2) ∪
      Set.range (fun c : Fin b × Fin e => V c.1 c.2)) with hEdef
  have hUE : ∀ i j, U i j ∈ E := fun i j =>
    IntermediateField.subset_adjoin K _ (Or.inl ⟨(i, j), rfl⟩)
  have hVE : ∀ i j, V i j ∈ E := fun i j =>
    IntermediateField.subset_adjoin K _ (Or.inr ⟨(i, j), rfl⟩)
  set raw : Set L := Set.range fun c : Fin q × ((Fin a ⊕ Fin m) ⊕ (Fin b ⊕ Fin e)) =>
    Sum.elim (Sum.elim (x c.1) (ξ c.1)) (Sum.elim (y c.1) (η c.1)) c.2 with hraw
  set proj := pairCoords (fun h => x h + U *ᵥ ξ h) (fun h => y h + V *ᵥ η h) with hproj
  let disc : Fin q × (Fin m ⊕ Fin e) → L := fun c => Sum.elim (ξ c.1) (η c.1) c.2
  have hEF : ∀ z ∈ E, z ∈ IntermediateField.adjoin E (proj ∪ Set.range disc) := fun z hz =>
    IntermediateField.algebraMap_mem _ (⟨z, hz⟩ : E)
  have hmemP : ∀ h i, (x h + U *ᵥ ξ h) i ∈ IntermediateField.adjoin E (proj ∪ Set.range disc) :=
    fun h i => IntermediateField.subset_adjoin E _
      (Or.inl (Set.mem_iUnion.mpr ⟨h, ⟨Sum.inl i, rfl⟩⟩))
  have hmemQ : ∀ h j, (y h + V *ᵥ η h) j ∈ IntermediateField.adjoin E (proj ∪ Set.range disc) :=
    fun h j => IntermediateField.subset_adjoin E _
      (Or.inl (Set.mem_iUnion.mpr ⟨h, ⟨Sum.inr j, rfl⟩⟩))
  have hmemξ : ∀ h i, ξ h i ∈ IntermediateField.adjoin E (proj ∪ Set.range disc) := fun h i =>
    IntermediateField.subset_adjoin E _ (Or.inr ⟨(h, Sum.inl i), rfl⟩)
  have hmemη : ∀ h j, η h j ∈ IntermediateField.adjoin E (proj ∪ Set.range disc) := fun h j =>
    IntermediateField.subset_adjoin E _ (Or.inr ⟨(h, Sum.inr j), rfl⟩)
  have hrawsub : raw ⊆ IntermediateField.adjoin E (proj ∪ Set.range disc) := by
    rintro _ ⟨⟨h, (i | i) | (j | j)⟩, rfl⟩
    · have hx : x h i = (x h + U *ᵥ ξ h) i - ∑ k, U i k * ξ h k := by
        simp [Matrix.mulVec, dotProduct]
      change x h i ∈ _
      rw [hx]
      exact sub_mem (hmemP h i) (sum_mem fun k _ => mul_mem (hEF _ (hUE i k)) (hmemξ h k))
    · exact hmemξ h i
    · have hy : y h j = (y h + V *ᵥ η h) j - ∑ k, V j k * η h k := by
        simp [Matrix.mulVec, dotProduct]
      change y h j ∈ _
      rw [hy]
      exact sub_mem (hmemQ h j) (sum_mem fun k _ => mul_mem (hEF _ (hVE j k)) (hmemη h k))
    · exact hmemη h j
  have h1 : ((q * (a + m + (b + e)) : ℕ) : Cardinal) ≤
      Algebra.trdeg K (IntermediateField.adjoin K raw) := by
    have := card_le_trdeg_of_mem hind (IntermediateField.adjoin K raw)
      fun c => IntermediateField.subset_adjoin K _ ⟨c, rfl⟩
    simpa using this
  have h2 := trdeg_adjoin_le_trdeg_add E raw
  have h3 : Algebra.trdeg E (IntermediateField.adjoin E raw) ≤
      Algebra.trdeg E (IntermediateField.adjoin E proj) + ((q * (m + e) : ℕ) : Cardinal) := by
    refine (trdeg_adjoin_le_add_of_subset_adjoin hrawsub).trans (add_le_add le_rfl ?_)
    refine (trdeg_adjoin_le_cardinalMk _).trans ((mk_range_le_card disc).trans (le_of_eq ?_))
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
  have hprojfin : Algebra.trdeg E (IntermediateField.adjoin E proj) < Cardinal.aleph0 := by
    have hp : proj = Set.range fun c : Fin q × (Fin a ⊕ Fin b) =>
        Sum.elim (x c.1 + U *ᵥ ξ c.1) (y c.1 + V *ᵥ η c.1) c.2 := by
      ext z
      simp only [hproj, pairCoords, Set.mem_iUnion, Set.mem_range, Prod.exists]
    rw [hp]
    exact trdeg_adjoin_range_lt_aleph0 _
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hprojfin
  have hKE : Algebra.trdeg K E ≤ Δ := hΔ
  have hall := h1.trans (h2.trans (add_le_add hKE h3))
  rw [hn] at hall ⊢
  norm_cast at hall ⊢
  have e1 : q * (a + m + (b + e)) = q * (a + b) + q * (m + e) := by ring
  omega

end Shift

/-- The raw dimensions of the shifted pair test: entry `s` is
`s (a + b - s) + s · drop + k (source + s - k)` with `k := min(s, cap)`. -/
theorem shifted_raw_eq (a b cap source drop : ℕ) :
    (determinantal a b).zipIdx.map (fun vs =>
        vs.1 + vs.2 * drop + min vs.2 cap * (source + vs.2 - min vs.2 cap)) =
      (List.range (min a b + 1)).map fun s =>
        s * (a + b - s) + s * drop + min s cap * (source + s - min s cap) := by
  apply List.ext_getElem
  · simp [length_determinantal]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range]
    rw [getElem_determinantal]
    simp

/-- The raw dimensions of the shifted pair test increase by at least one at each step up to
`min(a, b)`. -/
theorem shifted_raw_step (a b cap source drop : ℕ) {j : ℕ} (hj : j + 1 ≤ min a b) :
    j * (a + b - j) + j * drop + min j cap * (source + j - min j cap) + 1 ≤
      (j + 1) * (a + b - (j + 1)) + (j + 1) * drop +
        min (j + 1) cap * (source + (j + 1) - min (j + 1) cap) := by
  have h1 := determinantal_step (N := a) (M := b) hj
  have h2 : j * drop ≤ (j + 1) * drop := Nat.mul_le_mul_right _ (Nat.le_succ j)
  have h3 : min j cap * (source + j - min j cap) ≤
      min (j + 1) cap * (source + (j + 1) - min (j + 1) cap) := by
    rcases lt_or_ge j cap with hjc | hjc
    · rw [min_eq_left hjc.le, min_eq_left (by omega : j + 1 ≤ cap),
        show source + j - j = source by omega, show source + (j + 1) - (j + 1) = source by omega]
      exact Nat.mul_le_mul_right _ (Nat.le_succ j)
    · rw [min_eq_right hjc, min_eq_right (by omega : cap ≤ j + 1)]
      exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Soundness of the shifted pair test. Let `K ⊆ L` be fields of characteristic zero such that
`L` has finite transcendence degree over `K`. Let `x_h ∈ L^a`, `ξ_h ∈ L^m`, `y_h ∈ L^b` and
`η_h ∈ L^e`, `h < 53`, have coordinates that are together algebraically independent over `K`. Let
`U` be an `a × m` matrix over `L` of rank at most `t`, let `V` be a `b × e` matrix over `L`, and
suppose that the entries of `U` and `V` generate a field of transcendence degree at most `Δ` over
`K`. Then the shifted pair test with output widths `a` and `b`, shift rank `t`, source width `m`,
additional width `e` and budget `Δ` is at most the pair rank of the `x_h + U ξ_h` and
`y_h + V η_h`. -/
theorem shifted_le_pairRank {K : Type*} {L : Type u} [Field K] [Field L] [CharZero K]
    [Algebra K L] [FinTrdeg K L] {a b m e t : ℕ} (x : Fin ProfileCheck.q → Fin a → L)
    (ξ : Fin ProfileCheck.q → Fin m → L) (y : Fin ProfileCheck.q → Fin b → L)
    (η : Fin ProfileCheck.q → Fin e → L)
    (hind : AlgebraicIndependent K
      fun c : Fin ProfileCheck.q × ((Fin a ⊕ Fin m) ⊕ (Fin b ⊕ Fin e)) =>
        Sum.elim (Sum.elim (x c.1) (ξ c.1)) (Sum.elim (y c.1) (η c.1)) c.2)
    (U : Matrix (Fin a) (Fin m) L) (hU : U.rank ≤ t) (V : Matrix (Fin b) (Fin e) L) (Δ : ℕ)
    (hΔ : Algebra.trdeg K (IntermediateField.adjoin K
      (Set.range (fun c : Fin a × Fin m => U c.1 c.2) ∪
        Set.range (fun c : Fin b × Fin e => V c.1 c.2))) ≤ Δ) :
    shifted a b t m e Δ ≤ pairRank (fun h => x h + U *ᵥ ξ h) (fun h => y h + V *ᵥ η h) := by
  set E := IntermediateField.adjoin K
    (Set.range (fun c : Fin a × Fin m => U c.1 c.2) ∪
      Set.range (fun c : Fin b × Fin e => V c.1 c.2)) with hEdef
  have htr := le_trdeg_pairCoords_add_of_shift x ξ y η hind U V Δ hΔ
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : FinTrdeg E L := finTrdeg_intermediateField E
  simp only [shifted]
  rw [shifted_raw_eq]
  refine pairTest_le_pairRank_of_raw _ _ (B := E) Δ htr _
    (fun j hj => shifted_raw_step a b t m e (j := j) hj) (fun Ω _ _ G hG hGvw => ?_)
    (elementary_le_pairRank (K := E) _ _ Δ htr)
  let _ : Algebra K Ω := ((algebraMap L Ω).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact trdeg_add_le_of_shift x ξ y η hind U hU V G hG hGvw

/-- In the retained mode `i`, the pair bound of the quotient boxes for the modes `i ≠ j` is a
shifted pair test: with `k := min(a, p_i)`, the bound at widths `a` and `b` is the shifted test
with output widths `a` and `b`, shift rank `k`, source width `source`, additional width `p_j` and
budget `k (a + source - k) + b p_j`. -/
theorem bottomPair_eq_shifted_left (p : Profile) (source : ℕ) {i j : ℕ} (hij : i ≠ j)
    (a b : ℕ) :
    bottomPair p (some i) source i j a b =
      shifted a b (min a (p.get i)) source (p.get j)
        (min a (p.get i) * (a + source - min a (p.get i)) + b * p.get j) := by
  simp [bottomPair, hij]

/-- In the retained mode `j`, the pair bound of the quotient boxes for the modes `i ≠ j` is the
shifted pair test with the roles of the two modes exchanged: with `k := min(b, p_j)`, it is the
shifted test with output widths `b` and `a`, shift rank `k`, source width `source`, additional
width `p_i` and budget `k (b + source - k) + a p_i`. -/
theorem bottomPair_eq_shifted_right (p : Profile) (source : ℕ) (i j a b : ℕ) :
    bottomPair p (some j) source i j a b =
      shifted b a (min b (p.get j)) source (p.get i)
        (min b (p.get j) * (b + source - min b (p.get j)) + a * p.get i) := by
  simp [bottomPair]

/-- Soundness of the pair bounds of the quotient boxes in the retained mode `i`. Let `i ≠ j`, let
`k := min(a, p_i)`, and let `K ⊆ L` be fields of characteristic zero such that `L` has finite
transcendence degree over `K`. Let `x_h ∈ L^a`, `ξ_h ∈ L^{source}`, `y_h ∈ L^b` and
`η_h ∈ L^{p_j}`, `h < 53`, have coordinates that are together algebraically independent over `K`.
Let `U` be an `a × source` matrix over `L` of rank at most `k` and `V` a `b × p_j` matrix over
`L`, whose entries generate a field of transcendence degree at most `k (a + source - k) + b p_j`
over `K`. Then the pair bound `bottomPair` with retained mode `i` at widths `a` and `b` is at most
the pair rank of the `x_h + U ξ_h` and `y_h + V η_h`. -/
theorem bottomPair_le_pairRank_left {K : Type*} {L : Type u} [Field K] [Field L] [CharZero K]
    [Algebra K L] [FinTrdeg K L] (p : Profile) (source : ℕ) {i j : ℕ} (hij : i ≠ j) {a b : ℕ}
    (x : Fin ProfileCheck.q → Fin a → L) (ξ : Fin ProfileCheck.q → Fin source → L)
    (y : Fin ProfileCheck.q → Fin b → L) (η : Fin ProfileCheck.q → Fin (p.get j) → L)
    (hind : AlgebraicIndependent K
      fun c : Fin ProfileCheck.q × ((Fin a ⊕ Fin source) ⊕ (Fin b ⊕ Fin (p.get j))) =>
        Sum.elim (Sum.elim (x c.1) (ξ c.1)) (Sum.elim (y c.1) (η c.1)) c.2)
    (U : Matrix (Fin a) (Fin source) L) (hU : U.rank ≤ min a (p.get i))
    (V : Matrix (Fin b) (Fin (p.get j)) L)
    (hΔ : Algebra.trdeg K (IntermediateField.adjoin K
      (Set.range (fun c : Fin a × Fin source => U c.1 c.2) ∪
        Set.range (fun c : Fin b × Fin (p.get j) => V c.1 c.2))) ≤
      (min a (p.get i) * (a + source - min a (p.get i)) + b * p.get j : ℕ)) :
    bottomPair p (some i) source i j a b ≤
      pairRank (fun h => x h + U *ᵥ ξ h) (fun h => y h + V *ᵥ η h) := by
  rw [bottomPair_eq_shifted_left p source hij a b]
  exact shifted_le_pairRank x ξ y η hind U hU V _ hΔ

/-- Soundness of the pair bounds of the quotient boxes in the retained mode `j`. With
`k := min(b, p_j)` and the hypotheses of `bottomPair_le_pairRank_left` for the shifted factor of
mode `j` of width `b` and the factor of mode `i` of width `a`, the pair bound `bottomPair` with
retained mode `j` at widths `a` and `b` is at most the pair rank of the `x_h + U ξ_h` and
`y_h + V η_h`. -/
theorem bottomPair_le_pairRank_right {K : Type*} {L : Type u} [Field K] [Field L] [CharZero K]
    [Algebra K L] [FinTrdeg K L] (p : Profile) (source : ℕ) (i j : ℕ) {a b : ℕ}
    (x : Fin ProfileCheck.q → Fin b → L) (ξ : Fin ProfileCheck.q → Fin source → L)
    (y : Fin ProfileCheck.q → Fin a → L) (η : Fin ProfileCheck.q → Fin (p.get i) → L)
    (hind : AlgebraicIndependent K
      fun c : Fin ProfileCheck.q × ((Fin b ⊕ Fin source) ⊕ (Fin a ⊕ Fin (p.get i))) =>
        Sum.elim (Sum.elim (x c.1) (ξ c.1)) (Sum.elim (y c.1) (η c.1)) c.2)
    (U : Matrix (Fin b) (Fin source) L) (hU : U.rank ≤ min b (p.get j))
    (V : Matrix (Fin a) (Fin (p.get i)) L)
    (hΔ : Algebra.trdeg K (IntermediateField.adjoin K
      (Set.range (fun c : Fin b × Fin source => U c.1 c.2) ∪
        Set.range (fun c : Fin a × Fin (p.get i) => V c.1 c.2))) ≤
      (min b (p.get j) * (b + source - min b (p.get j)) + a * p.get i : ℕ)) :
    bottomPair p (some j) source i j a b ≤
      pairRank (fun h => x h + U *ᵥ ξ h) (fun h => y h + V *ᵥ η h) := by
  rw [bottomPair_eq_shifted_right p source i j a b]
  exact shifted_le_pairRank x ξ y η hind U hU V _ hΔ

end OpenTanuki.Additivity.ExplicitPair.StripBound
