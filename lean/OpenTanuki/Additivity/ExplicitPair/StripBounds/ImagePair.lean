import OpenTanuki.Additivity.ExplicitPair.StripBounds.RelativeFlag
import OpenTanuki.Additivity.ExplicitPair.StripBounds.PairTest

/-!
# Strip bounds: the ordinary bound for the pairs of restored images

In the recurrence of restored images, the factor `x ∈ F^n` of a mode is seen in the coordinates
`(Φ x, Γ x) ∈ F^{f + n}`, where `Φ` is an `f × n` matrix of full row rank and `Γ` is an `n × n`
matrix over `ℚ`. At `a` restored image directions the box retains the first `f + a` of these
coordinates, that is, the vector `R x` for the matrix `R` with the rows of `Φ` followed by the
first `a` rows of `Γ`.

The entries of `Φ` can have any transcendence degree over `ℚ`. Only the row space of `R` matters
for a pair rank, and since `R` contains `a` rows over `ℚ`, that row space has a chart with few
parameters (`exists_chart`). Let `K ⊆ L` be fields, let `A` be an `f × N` matrix over `L` and let
`B` be an `a × N` matrix over `K` such that the stacked matrix `R = (A; B)` has full row rank
`f + a`. Then `R = M P` for an invertible `M` and a matrix `P` whose entries generate a field of
transcendence degree at most `f (N - f - a)` over `K`.

Indeed, choose `f + a` columns `e` where `R` is invertible and put `P := R_e⁻¹ R`, which has the
identity in the columns `e`. The rows of `B` lie in the row space, so `B = B_e P`, where `B_e`
has rank `a` and entries in `K`. Hence every column of `P` is determined over `K` by its
coordinates outside `a` pivot rows of `B_e`, and the entries of `P` lie in the field generated
over `K` by its `f (N - f - a)` entries outside these rows and outside the columns `e`.

For the explicit pair this gives the ordinary bound of the image pairs
(`ordinary_le_pairRank_stackRows`). Let `x_{ih}` be the generic core factors of side `s`. For two
distinct modes `i ≠ j`, the pair rank of the vectors `(Φ_i x_{ih}, Γ_i x_{ih})` and
`(Φ_j x_{jh}, Γ_j x_{jh})` with the first `f_i + a` and `f_j + b` coordinates retained is at least
the ordinary pair test with raw widths `n_i` and `n_j`, output widths `f_i + a` and `f_j + b` and
budget `f_i (n_i - f_i - a) + f_j (n_j - f_j - b)`.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki OpenTanuki.Additivity.ExplicitPair.ProfileCheck Cardinal

variable {L : Type*} [Field L]

/-- Invertible matrices on both factors keep the pair rank. -/
theorem pairRank_mulVec_of_isUnit {q a b : ℕ} (M : Matrix (Fin a) (Fin a) L)
    (M' : Matrix (Fin b) (Fin b) L) (hM : IsUnit M) (hM' : IsUnit M') (v : Fin q → Fin a → L)
    (w : Fin q → Fin b → L) :
    pairRank (fun h => M *ᵥ v h) (fun h => M' *ᵥ w h) = pairRank v w := by
  refine le_antisymm (pairRank_mulVec_le M M' v w) ?_
  have := pairRank_mulVec_le M⁻¹ M'⁻¹ (fun h => M *ᵥ v h) (fun h => M' *ᵥ w h)
  have h1 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have h2 : M'⁻¹ * M' = 1 := Matrix.nonsing_inv_mul M' ((Matrix.isUnit_iff_isUnit_det M').mp hM')
  simp only [Matrix.mulVec_mulVec, h1, h2, Matrix.one_mulVec] at this
  exact this

/-- A matrix of full row rank has an invertible square submatrix on some columns. -/
theorem exists_cols_det_ne_zero {m N : ℕ} (R : Matrix (Fin m) (Fin N) L) (h : m ≤ R.rank) :
    ∃ e : Fin m → Fin N, (R.submatrix id e).det ≠ 0 := by
  classical
  obtain ⟨r, e, hdet⟩ := OpenTanuki.exists_submatrix_det_ne_zero_of_le_rank R h
  have hr : Function.Injective r := by
    intro i i' hii'
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne (by ext k; simp [Matrix.submatrix_apply, hii']))
  have hrb : Function.Bijective r := Finite.injective_iff_bijective.mp hr
  refine ⟨e, fun h0 => hdet ?_⟩
  have : R.submatrix r e = (R.submatrix id e).submatrix (Equiv.ofBijective r hrb) id := rfl
  rw [this, Matrix.det_permute, h0, mul_zero]

/-- The rows of a matrix of full row rank are linearly independent. -/
theorem linearIndependent_row_of_le_rank {m N : ℕ} (R : Matrix (Fin m) (Fin N) L)
    (h : m ≤ R.rank) : LinearIndependent L R.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
    ← Matrix.rank_eq_finrank_span_row]
  exact le_antisymm h R.rank_le_height

/-- The pivot chart of a row space with rows over a subfield. Let `K ⊆ L` be fields and let `R`
be an `(f + a) × N` matrix over `L` of rank at least `f + a` whose last `a` rows have entries in
`K`. Then there is an invertible matrix `M` such that `M R` has rank at least `f + a` and its
entries generate a field of transcendence degree at most `f (N - f - a)` over `K`. -/
theorem exists_chart_of_rows {K : Type*} [Field K] [Algebra K L] {f a N : ℕ}
    (R : Matrix (Fin (f + a)) (Fin N) L) (hR : f + a ≤ R.rank) (B : Matrix (Fin a) (Fin N) K)
    (hB : ∀ t c, R (Fin.natAdd f t) c = algebraMap K L (B t c)) :
    ∃ (M : Matrix (Fin (f + a)) (Fin (f + a)) L), IsUnit M ∧ f + a ≤ (M * R).rank ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun c : Fin (f + a) × Fin N =>
        (M * R) c.1 c.2)) ≤ (f * (N - (f + a)) : ℕ) := by
  classical
  obtain ⟨e, hdet⟩ := exists_cols_det_ne_zero R hR
  obtain ⟨Re, hRe⟩ : ∃ Re : Matrix (Fin (f + a)) (Fin (f + a)) L, Re = R.submatrix id e :=
    ⟨_, rfl⟩
  rw [← hRe] at hdet
  have hReu : IsUnit Re := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinv : Re⁻¹ * Re = 1 := Matrix.nonsing_inv_mul Re (isUnit_iff_ne_zero.mpr hdet)
  have hinv' : Re * Re⁻¹ = 1 := Matrix.mul_nonsing_inv Re (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin (f + a)) (Fin N) L, P = Re⁻¹ * R := ⟨_, rfl⟩
  have hPe : P.submatrix id e = 1 := by
    rw [← hinv]
    ext s t
    rw [hP, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, hRe]
    rfl
  have he : Function.Injective e := by
    intro t t' htt'
    by_contra hne
    have hz : (R.submatrix id e).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun k => by simp [Matrix.submatrix_apply, htt'])
    rw [← hRe] at hz
    exact hdet hz
  refine ⟨Re⁻¹, (Matrix.isUnit_nonsing_inv_iff).mpr hReu, ?_, ?_⟩
  · rw [← hP]
    have := P.rank_submatrix_le id e
    rw [hPe, Matrix.rank_one, Fintype.card_fin] at this
    exact this
  · rw [← hP]
    -- The last rows lie in the row space: they are `B_e P`.
    have hRP : R = Re * P := by rw [hP, ← Matrix.mul_assoc, hinv', Matrix.one_mul]
    let B' : Matrix (Fin a) (Fin N) L := fun t c => R (Fin.natAdd f t) c
    let Be : Matrix (Fin a) (Fin (f + a)) L := fun t s => Re (Fin.natAdd f t) s
    have hBP : Be * P = B' := by
      ext t c
      have := congrFun (congrFun hRP (Fin.natAdd f t)) c
      rw [Matrix.mul_apply] at this
      rw [Matrix.mul_apply]
      exact this.symm
    have hBind : LinearIndependent L B'.row := by
      have : B'.row = R.row ∘ Fin.natAdd f := rfl
      rw [this]
      exact (linearIndependent_row_of_le_rank R hR).comp _ (Fin.natAdd_injective a f)
    have hBrank : a ≤ B'.rank := by
      rw [hBind.rank_matrix, Fintype.card_fin]
    have hBerank : a ≤ Be.rank := by
      have := Matrix.rank_mul_le_left Be P
      rw [hBP] at this
      exact hBrank.trans this
    have hBeE : ∀ t s, Be t s ∈ (⊥ : IntermediateField K L) := by
      intro t s
      have : Be t s = algebraMap K L (B t (e s)) := by
        change Re (Fin.natAdd f t) s = _
        rw [hRe, Matrix.submatrix_apply, id, hB]
      rw [this]
      exact IntermediateField.algebraMap_mem _ _
    obtain ⟨T, hT, hTmem⟩ := exists_pivots_mem_adjoin Be hBerank hBeE
    -- The entries of `P` lie in the field generated by its free entries.
    let free : Set L := (fun c : Fin (f + a) × Fin N => P c.1 c.2) ''
      {c | c.1 ∉ Set.range T ∧ c.2 ∉ Set.range e}
    have hmem : ∀ s c, P s c ∈ IntermediateField.adjoin K free := by
      intro s c
      by_cases hc : c ∈ Set.range e
      · obtain ⟨t, rfl⟩ := hc
        have : P s (e t) = (1 : Matrix (Fin (f + a)) (Fin (f + a)) L) s t := by
          rw [← hPe]
          rfl
        rw [this, Matrix.one_apply]
        split_ifs
        · exact one_mem _
        · exact zero_mem _
      · have h1 := hTmem (fun s => P s c) s
        have h2 : (IntermediateField.adjoin (⊥ : IntermediateField K L)
            (Set.range (Be *ᵥ fun s => P s c) ∪ (fun s => P s c) '' (Set.range T)ᶜ)).restrictScalars
              K ≤ IntermediateField.adjoin K free := by
          rw [IntermediateField.restrictScalars_adjoin_eq_sup, bot_sup_eq]
          refine IntermediateField.adjoin_le_iff.mpr ?_
          rintro _ (⟨t, rfl⟩ | ⟨s', hs', rfl⟩)
          · have : (Be *ᵥ fun s => P s c) t = algebraMap K L (B t c) := by
              have := congrFun (congrFun hBP t) c
              rw [Matrix.mul_apply] at this
              rw [← hB]
              exact this
            rw [this]
            exact IntermediateField.algebraMap_mem _ _
          · exact IntermediateField.subset_adjoin K _ ⟨(s', c), ⟨hs', hc⟩, rfl⟩
        exact h2 h1
    have hsub : Set.range (fun c : Fin (f + a) × Fin N => P c.1 c.2) ⊆
        IntermediateField.adjoin K free := by
      rintro _ ⟨c, rfl⟩
      exact hmem c.1 c.2
    refine (trdeg_adjoin_le_of_subset_adjoin hsub).trans
      ((trdeg_adjoin_le_cardinalMk free).trans ?_)
    -- Count the free entries.
    let rows : Finset (Fin (f + a)) := (Finset.univ.image T)ᶜ
    let cols : Finset (Fin N) := (Finset.univ.image e)ᶜ
    let S : Finset L := (rows ×ˢ cols).image fun c : Fin (f + a) × Fin N => P c.1 c.2
    have hfree : free ⊆ ↑S := by
      rintro _ ⟨c, ⟨h1, h2⟩, rfl⟩
      simp only [S, Finset.coe_image, Finset.coe_product]
      refine ⟨c, ?_, rfl⟩
      simp only [Set.mem_prod, Finset.mem_coe, rows, cols, Finset.mem_compl, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨t, ht⟩ => h1 ⟨t, ht⟩, fun ⟨t, ht⟩ => h2 ⟨t, ht⟩⟩
    have hrows : rows.card = f := by
      simp only [rows, Finset.card_compl, Fintype.card_fin,
        Finset.card_image_of_injective _ hT, Finset.card_univ]
      omega
    have hcols : cols.card = N - (f + a) := by
      simp only [cols, Finset.card_compl, Fintype.card_fin,
        Finset.card_image_of_injective _ he, Finset.card_univ]
    calc #free ≤ #(↑S : Set L) := Cardinal.mk_le_mk_of_subset hfree
      _ = (S.card : Cardinal) := Cardinal.mk_coe_finset
      _ ≤ ((f * (N - (f + a)) : ℕ) : Cardinal) := by
          refine Nat.cast_le.mpr (Finset.card_image_le.trans ?_)
          rw [Finset.card_product, hrows, hcols]

/-- The pivot chart of a stacked matrix. Let `K ⊆ L` be fields, let `A` be an `f × N` matrix over
`L` and `B` an `a × N` matrix over `K`, and suppose the matrix with the rows of `A` followed by the
rows of `B` has rank at least `f + a`. Then there is an invertible matrix `M` such that `M` times
the stacked matrix has rank at least `f + a` and entries that generate a field of transcendence
degree at most `f (N - f - a)` over `K`. -/
theorem exists_chart {K : Type*} [Field K] [Algebra K L] {f a N : ℕ}
    (A : Matrix (Fin f) (Fin N) L) (B : Matrix (Fin a) (Fin N) K)
    (hR : f + a ≤ (stackRows A (B.map (algebraMap K L))).rank) :
    ∃ (M : Matrix (Fin (f + a)) (Fin (f + a)) L), IsUnit M ∧
      f + a ≤ (M * stackRows A (B.map (algebraMap K L))).rank ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun c : Fin (f + a) × Fin N =>
        (M * stackRows A (B.map (algebraMap K L))) c.1 c.2)) ≤ (f * (N - (f + a)) : ℕ) :=
  exists_chart_of_rows _ hR B fun t c => by rw [stackRows_natAdd, Matrix.map_apply]

/-! ## The ordinary bound for the explicit pair -/

/-- The ordinary bound for the pairs of restored images. Let `x_{ih}` be the generic core factors
of side `s`, and let `i ≠ j` be two modes. For each of them let `Φ` be a matrix with `f` rows over
the algebraic closure `F` of `ℚ(z)` and `Γ` a square matrix over `ℚ`, and suppose that the rows of
`Φ_i` followed by the first `a` rows of `Γ_i` have rank `f_i + a`, and similarly for `j` and `b`.
Then the pair rank of the vectors `(Φ_i x_{ih}, Γ_i x_{ih})` and `(Φ_j x_{jh}, Γ_j x_{jh})`, with
the first `f_i + a` and `f_j + b` coordinates retained, is at least the ordinary pair test with
`53` pairs, raw widths `n_i` and `n_j`, output widths `f_i + a` and `f_j + b` and budget
`f_i (n_i - f_i - a) + f_j (n_j - f_j - b)`. -/
theorem ordinary_le_pairRank_stackRows (s : Fin 2) {i j : Fin 3} (hij : i ≠ j) {fi fj a b : ℕ}
    (Φi : Matrix (Fin fi) (Fin (explicitShape.n i)) Explicit.GenericField)
    (Φj : Matrix (Fin fj) (Fin (explicitShape.n j)) Explicit.GenericField)
    (Γi : Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i)) ℚ)
    (Γj : Matrix (Fin (explicitShape.n j)) (Fin (explicitShape.n j)) ℚ)
    (ha : a ≤ explicitShape.n i) (hb : b ≤ explicitShape.n j)
    (hRi : fi + a ≤ (stackRows Φi ((Γi.submatrix (Fin.castLE ha) id).map
      (algebraMap ℚ Explicit.GenericField))).rank)
    (hRj : fj + b ≤ (stackRows Φj ((Γj.submatrix (Fin.castLE hb) id).map
      (algebraMap ℚ Explicit.GenericField))).rank) :
    ordinary 53 (explicitShape.n i) (explicitShape.n j) (fi + a) (fj + b)
        (fi * (explicitShape.n i - (fi + a)) + fj * (explicitShape.n j - (fj + b))) ≤
      pairRank
        (fun h => mask (initial (fi + explicitShape.n i) (fi + a))
          (stackRows Φi (Γi.map (algebraMap ℚ Explicit.GenericField)) *ᵥ
            Explicit.genericParams.x s i h))
        (fun h => mask (initial (fj + explicitShape.n j) (fj + b))
          (stackRows Φj (Γj.map (algebraMap ℚ Explicit.GenericField)) *ᵥ
            Explicit.genericParams.x s j h)) := by
  have := finTrdeg_genericField
  -- Pass to the truncated vectors `R x`.
  rw [pairRank_mask_initial_eq (Nat.add_le_add_left ha fi), pairRank_comm,
    pairRank_mask_initial_eq (Nat.add_le_add_left hb fj), pairRank_comm]
  simp only [truncate_stackRows_mulVec ha, truncate_stackRows_mulVec hb]
  have hmap : ∀ {m n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℚ) (hmn : m ≤ n),
      (Γ.map (algebraMap ℚ Explicit.GenericField)).submatrix (Fin.castLE hmn) id =
        (Γ.submatrix (Fin.castLE hmn) id).map (algebraMap ℚ Explicit.GenericField) := by
    intro m n Γ hmn
    rfl
  rw [hmap Γi ha, hmap Γj hb]
  obtain ⟨Mi, hMi, hPi, hΔi⟩ := exists_chart Φi (Γi.submatrix (Fin.castLE ha) id) hRi
  obtain ⟨Mj, hMj, hPj, hΔj⟩ := exists_chart Φj (Γj.submatrix (Fin.castLE hb) id) hRj
  rw [← pairRank_mulVec_of_isUnit Mi Mj hMi hMj]
  simp only [Matrix.mulVec_mulVec]
  refine ordinary_le_pairRank_of_rank _ _ (algebraicIndependent_corePair s hij) _ _ hPi hPj _ ?_
  refine (trdeg_adjoin_union_le _ _).trans ?_
  rw [Nat.cast_add]
  exact add_le_add hΔi hΔj

/-- The pivot chart of a matrix of full row rank. Let `K ⊆ L` be fields and let `P` be an `m × N`
matrix over `L` of rank at least `m`. Then there is an invertible matrix `M` such that `M P` has
rank at least `m` and its entries generate a field of transcendence degree at most `m (N - m)`
over `K`. -/
theorem exists_chart_full {K : Type*} [Field K] [Algebra K L] {m N : ℕ}
    (P : Matrix (Fin m) (Fin N) L) (hP : m ≤ P.rank) :
    ∃ (M : Matrix (Fin m) (Fin m) L), IsUnit M ∧ m ≤ (M * P).rank ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun c : Fin m × Fin N =>
        (M * P) c.1 c.2)) ≤ (m * (N - m) : ℕ) :=
  exists_chart_of_rows (f := m) (a := 0) P hP (0 : Matrix (Fin 0) (Fin N) K) fun t => t.elim0

/-- The coordinates of two distinct generic core factors, over all `53` terms, are algebraically
independent over `ℚ`. The factors are those of side `s` in mode `i` and of side `s'` in mode `j`,
with `(s, i) ≠ (s', j)`. -/
theorem algebraicIndependent_factorPair {s s' : Fin 2} {i j : Fin 3} (hne : (s, i) ≠ (s', j)) :
    AlgebraicIndependent ℚ fun c : Fin 53 × (Fin (explicitShape.n i) ⊕ Fin (explicitShape.n j)) =>
      Sum.elim (Explicit.genericParams.x s i c.1) (Explicit.genericParams.x s' j c.1) c.2 := by
  let g : Fin 53 × (Fin (explicitShape.n i) ⊕ Fin (explicitShape.n j)) → explicitShape.CoreVar
    | (h, Sum.inl d) => ⟨s, i, h, d⟩
    | (h, Sum.inr d) => ⟨s', j, h, d⟩
  have hg : Function.Injective g := by
    rintro ⟨h, d | d⟩ ⟨h', d' | d'⟩ e <;>
      simp only [g, Sigma.mk.inj_iff, heq_eq_eq, true_and] at e
    · have h1 : h = h' := congrArg Prod.fst e
      have h2 : d = d' := congrArg Prod.snd e
      subst h1 h2
      rfl
    · exact absurd (Prod.ext e.1 (by simpa using e.2.1)) hne
    · exact absurd (Prod.ext e.1.symm (by simpa using e.2.1.symm)) hne
    · have h1 : h = h' := congrArg Prod.fst e
      have h2 : d = d' := congrArg Prod.snd e
      subst h1 h2
      rfl
  have := Explicit.algebraicIndependent_genericParams.comp g hg
  convert this using 1
  funext c
  rcases c with ⟨h, d | d⟩ <;> rfl

/-- The ordinary bound for projections of two distinct generic core factors. Let `x` be the
generic core factor of side `s` in mode `i` and `x'` that of side `s'` in mode `j`, with
`(s, i) ≠ (s', j)`, and let `P` and `Q` be matrices over `F` with `a` and `b` rows and full row
rank. Then the pair rank of the `P x_h` and `Q x'_h` is at least the ordinary pair test with `53`
pairs, raw widths `n_i` and `n_j`, output widths `a` and `b` and budget
`a (n_i - a) + b (n_j - b)`. -/
theorem ordinary_le_pairRank_factors {s s' : Fin 2} {i j : Fin 3} (hne : (s, i) ≠ (s', j))
    {a b : ℕ} (P : Matrix (Fin a) (Fin (explicitShape.n i)) Explicit.GenericField)
    (Q : Matrix (Fin b) (Fin (explicitShape.n j)) Explicit.GenericField) (hP : a ≤ P.rank)
    (hQ : b ≤ Q.rank) :
    ordinary 53 (explicitShape.n i) (explicitShape.n j) a b
        (a * (explicitShape.n i - a) + b * (explicitShape.n j - b)) ≤
      pairRank (fun h => P *ᵥ Explicit.genericParams.x s i h)
        (fun h => Q *ᵥ Explicit.genericParams.x s' j h) := by
  have := finTrdeg_genericField
  obtain ⟨M, hM, hMP, hΔP⟩ := exists_chart_full (K := ℚ) P hP
  obtain ⟨M', hM', hMQ, hΔQ⟩ := exists_chart_full (K := ℚ) Q hQ
  rw [← pairRank_mulVec_of_isUnit M M' hM hM']
  simp only [Matrix.mulVec_mulVec]
  refine ordinary_le_pairRank_of_rank _ _ (algebraicIndependent_factorPair hne) _ _ hMP hMQ _ ?_
  refine (trdeg_adjoin_union_le _ _).trans ?_
  rw [Nat.cast_add]
  exact add_le_add hΔP hΔQ

end OpenTanuki.Additivity.ExplicitPair.StripBound
