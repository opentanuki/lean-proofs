import OpenTanuki.Additivity.ExplicitPair.StripBounds.RelativeFlag

/-!
# Strip bounds: box projections of spaces of matrices

The recurrence of restored images gains, at each step, the dimension of a space of matrices
projected to a box of retained coordinates. This space is spanned by pair products and by sums
of two pair products, so it is not a pair span. This module extends the linear algebra of pair
ranks to an arbitrary space `S` of `a × b` matrices.

* Box projections (`boxProj`). For sets `I` of rows and `J` of columns, `boxProj I J` replaces
  the entries outside `I × J` by zero.
* Submodularity and concavity (`finrank_boxProj_union_add_inter_le`,
  `finrank_boxProj_initial_concave`). The dimension of the projection of `S` is submodular in the
  retained rows, and an exchange condition makes it concave along initial segments, as for pair
  ranks. The same holds for the columns.
* Closure with prefixed coordinates (`closeTable_le_finrank_boxProj`). If the dimension with the
  first `f` rows, the first `f'` columns and the shifts of sets `I` and `J` retained depends only
  on `|I|` and `|J|`, then the closure of every table of lower bounds stays below the dimensions
  of the boxes of initial segments.
* Generic flags (`exists_relative_flags_span`). For families of matrices `A_t`, generic matrices
  `G_i` over an infinite subfield give this exchange property for the spaces spanned by
  `Z_i A_t Z_jᵀ`, where `Z_i` has the rows of a fixed matrix `Φ_i` followed by the rows of `G_i`.
  The proof is that of `exists_relative_flags`.
* Steps (`finrank_map_boxMask_add_le_span₀` and its companions). If the box projections of
  tensors of a space `W` give the slices `M_t` at a new coordinate `x`, then adding `x` raises
  the dimension of the projection of `W` by at least the dimension of the span of the `M_t`.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki OpenTanuki.Additivity.ExplicitPair.ProfileCheck

variable {L : Type*} [Field L]

/-! ## Box projections -/

/-- The projection of `a × b` matrices to the box `I × J`: the entries outside the box are
replaced by zero. -/
def boxProj {a b : ℕ} (I : Finset (Fin a)) (J : Finset (Fin b)) :
    Matrix (Fin a) (Fin b) L →ₗ[L] Matrix (Fin a) (Fin b) L :=
  sandwich (keep I) (keep J)

theorem boxProj_apply {a b : ℕ} (I : Finset (Fin a)) (J : Finset (Fin b))
    (M : Matrix (Fin a) (Fin b) L) (r : Fin a) (c : Fin b) :
    boxProj I J M r c = if r ∈ I then (if c ∈ J then M r c else 0) else 0 := by
  change (keep I * M * (keep J)ᵀ) r c = _
  rw [keep, keep, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  split_ifs <;> simp

/-- The box projection of a pair product is the pair product of the masked factors. -/
theorem boxProj_vecMulVec {a b : ℕ} (I : Finset (Fin a)) (J : Finset (Fin b)) (v : Fin a → L)
    (w : Fin b → L) : boxProj I J (vecMulVec v w) = vecMulVec (mask I v) (mask J w) := by
  ext r c
  rw [boxProj_apply]
  simp only [vecMulVec_apply, mask]
  split_ifs <;> simp

/-- The box projection to all rows and columns `J` followed by the row mask of `I` is the box
projection to `I × J`. -/
theorem rowMask_boxProj {a b : ℕ} (I : Finset (Fin a)) (J : Finset (Fin b))
    (M : Matrix (Fin a) (Fin b) L) :
    rowMask I (boxProj Finset.univ J M) = boxProj I J M := by
  ext r c
  have h1 : rowMask I (boxProj Finset.univ J M) r c = if r ∈ I then boxProj Finset.univ J M r c
      else 0 := by
    change (Matrix.diagonal (fun i => if i ∈ I then (1 : L) else 0) * _ *
      (1 : Matrix (Fin b) (Fin b) L)ᵀ) r c = _
    rw [Matrix.transpose_one, Matrix.mul_one, Matrix.diagonal_mul]
    split_ifs <;> simp
  rw [h1, boxProj_apply, boxProj_apply]
  simp

/-- Box projections commute with the transpose. -/
theorem boxProj_transpose {a b : ℕ} (I : Finset (Fin a)) (J : Finset (Fin b))
    (M : Matrix (Fin a) (Fin b) L) : (boxProj I J M)ᵀ = boxProj J I Mᵀ := by
  ext r c
  rw [Matrix.transpose_apply, boxProj_apply, boxProj_apply, Matrix.transpose_apply]
  split_ifs <;> simp

/-! ## Submodularity and concavity -/

/-- Submodularity of the row masks of an arbitrary space of matrices. -/
theorem finrank_map_rowMask_union_add_inter_le {a b : ℕ}
    (S : Submodule L (Matrix (Fin a) (Fin b) L)) (I J : Finset (Fin a)) :
    finrank L (S.map (rowMask (I ∪ J))) + finrank L (S.map (rowMask (I ∩ J))) ≤
      finrank L (S.map (rowMask I)) + finrank L (S.map (rowMask J)) := by
  classical
  set X : Finset (Fin a) → Submodule L (Matrix (Fin a) (Fin b) L) :=
    fun K => S ⊓ LinearMap.ker (rowMask K)
  have hr : ∀ K : Finset (Fin a), finrank L (S.map (rowMask K)) + finrank L ↥(X K) =
      finrank L S := fun K => finrank_map_add_finrank_inf_ker _ _
  have hU : X (I ∪ J) = X I ⊓ X J := by
    ext M
    simp only [X, Submodule.mem_inf, mem_ker_rowMask, Finset.mem_union]
    constructor
    · rintro ⟨hS, h⟩
      exact ⟨⟨hS, fun i hi => h i (Or.inl hi)⟩, ⟨hS, fun i hi => h i (Or.inr hi)⟩⟩
    · rintro ⟨⟨hS, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hS, fun i hi => hi.elim (h1 i) (h2 i)⟩
  have hI : X I ⊔ X J ≤ X (I ∩ J) := by
    refine sup_le (fun M hM => ⟨hM.1, ?_⟩) (fun M hM => ⟨hM.1, ?_⟩)
    · exact mem_ker_rowMask.mpr fun i hi => mem_ker_rowMask.mp hM.2 i (Finset.mem_inter.mp hi).1
    · exact mem_ker_rowMask.mpr fun i hi => mem_ker_rowMask.mp hM.2 i (Finset.mem_inter.mp hi).2
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X I) (X J)
  have h2 := Submodule.finrank_mono hI
  rw [← hU] at h1
  have := hr (I ∪ J)
  have := hr (I ∩ J)
  have := hr I
  have := hr J
  omega

/-- The projection of `S` to `I × J` is the row mask of `I` applied to its projection to all rows
and the columns `J`. -/
theorem map_boxProj_eq {a b : ℕ} (S : Submodule L (Matrix (Fin a) (Fin b) L)) (I : Finset (Fin a))
    (J : Finset (Fin b)) :
    S.map (boxProj I J) = (S.map (boxProj Finset.univ J)).map (rowMask I) := by
  rw [← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun M => (rowMask_boxProj I J M).symm

/-- The dimension of a box projection does not change under the transpose. -/
theorem finrank_map_boxProj_transpose {a b : ℕ} (S : Submodule L (Matrix (Fin a) (Fin b) L))
    (I : Finset (Fin a)) (J : Finset (Fin b)) :
    finrank L (S.map (boxProj I J)) =
      finrank L ((S.map (Matrix.transposeLinearEquiv (Fin a) (Fin b) L L).toLinearMap).map
        (boxProj J I)) := by
  rw [← Submodule.map_comp]
  have : (boxProj J I).comp (Matrix.transposeLinearEquiv (Fin a) (Fin b) L L).toLinearMap =
      (Matrix.transposeLinearEquiv (Fin a) (Fin b) L L).toLinearMap.comp (boxProj I J) := by
    refine LinearMap.ext fun M => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.transposeLinearEquiv_apply]
    exact (boxProj_transpose I J M).symm
  rw [this, Submodule.map_comp, LinearEquiv.finrank_map_eq]

/-- Concavity along initial segments of rows from an exchange condition. Write `u(d)` for the
dimension of the projection of `S` to the first `d` rows and the columns `J`. If retaining the
rows `0, …, d - 2` and `d` gives the same dimension as retaining `0, …, d - 1`, then
`u(d + 1) + u(d - 1) ≤ 2 u(d)`. -/
theorem finrank_boxProj_initial_concave {a b : ℕ} (S : Submodule L (Matrix (Fin a) (Fin b) L))
    (J : Finset (Fin b)) {d : ℕ} (hd : 0 < d) (hda : d < a)
    (hex : finrank L (S.map (boxProj (insert ⟨d, hda⟩ (initial a (d - 1))) J)) =
      finrank L (S.map (boxProj (initial a d) J))) :
    finrank L (S.map (boxProj (initial a (d + 1)) J)) +
        finrank L (S.map (boxProj (initial a (d - 1)) J)) ≤
      2 * finrank L (S.map (boxProj (initial a d) J)) := by
  have hU : initial a d ∪ insert ⟨d, hda⟩ (initial a (d - 1)) = initial a (d + 1) := by
    ext i
    simp only [initial, Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff]
    omega
  have hI : initial a d ∩ insert ⟨d, hda⟩ (initial a (d - 1)) = initial a (d - 1) := by
    ext i
    simp only [initial, Finset.mem_inter, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff]
    omega
  have := finrank_map_rowMask_union_add_inter_le (S.map (boxProj Finset.univ J)) (initial a d)
    (insert ⟨d, hda⟩ (initial a (d - 1)))
  rw [hU, hI] at this
  simp only [← map_boxProj_eq] at this
  rw [hex] at this
  omega

/-- Monotonicity of box projections in the retained rows. -/
theorem finrank_boxProj_mono_left {a b : ℕ} (S : Submodule L (Matrix (Fin a) (Fin b) L))
    {I I' : Finset (Fin a)} (hII' : I ⊆ I') (J : Finset (Fin b)) :
    finrank L (S.map (boxProj I J)) ≤ finrank L (S.map (boxProj I' J)) := by
  have : S.map (boxProj I J) = (S.map (boxProj I' J)).map (boxProj I Finset.univ) := by
    rw [← Submodule.map_comp]
    congr 1
    refine LinearMap.ext fun M => ?_
    ext r c
    simp only [LinearMap.comp_apply, boxProj_apply, Finset.mem_univ, if_true]
    by_cases hr : r ∈ I
    · simp [hr, hII' hr]
    · simp [hr]
  rw [this]
  exact Submodule.finrank_map_le _ _

/-- Monotonicity of box projections in the retained columns. -/
theorem finrank_boxProj_mono_right {a b : ℕ} (S : Submodule L (Matrix (Fin a) (Fin b) L))
    (I : Finset (Fin a)) {J J' : Finset (Fin b)} (hJJ' : J ⊆ J') :
    finrank L (S.map (boxProj I J)) ≤ finrank L (S.map (boxProj I J')) := by
  rw [finrank_map_boxProj_transpose, finrank_map_boxProj_transpose S I J']
  exact finrank_boxProj_mono_left _ hJJ' I

/-! ## Closure with prefixed coordinates -/

/-- The closure bound for box projections with prefixed coordinates. Let `S` be a space of
`(f + n) × (f' + n')` matrices such that the dimension of its projection to the box of the first
`f` rows, the first `f'` columns and the shifts of sets `I` and `J` depends only on `|I|` and
`|J|`. Let `u(x, y)` be the dimension of its projection to the first `f + x` rows and the first
`f' + y` columns. Then the closure of every table `t ≤ u` on `{0, …, A} × {0, …, B}` stays below
`u`, for `A ≤ n` and `B ≤ n'`. -/
theorem closeTable_le_finrank_boxProj {f n f' n' A B : ℕ}
    (S : Submodule L (Matrix (Fin (f + n)) (Fin (f' + n')) L)) (hA : A ≤ n) (hB : B ≤ n')
    (hex : ∀ (I : Finset (Fin n)) (J : Finset (Fin n')),
      finrank L (S.map (boxProj (extSet f n I) (extSet f' n' J))) =
        finrank L (S.map (boxProj (extSet f n (initial n I.card))
          (extSet f' n' (initial n' J.card)))))
    (t : ℕ → ℕ → ℕ)
    (ht : ∀ x < A + 1, ∀ y < B + 1, t x y ≤
      finrank L (S.map (boxProj (initial (f + n) (f + x)) (initial (f' + n') (f' + y))))) :
    ∀ x < A + 1, ∀ y < B + 1, closeTable (A + 1) (B + 1) t x y ≤
      finrank L (S.map (boxProj (initial (f + n) (f + x)) (initial (f' + n') (f' + y)))) := by
  classical
  have hsub : ∀ {m x y : ℕ}, x ≤ y → initial m x ⊆ initial m y := by
    intro m x y hxy a ha
    simp only [initial, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    omega
  refine closeTable_le_of_concave ht ?_ ?_ ?_ ?_
  · intro x y _ _
    exact finrank_boxProj_mono_left _ (hsub (by omega)) _
  · intro x y hx0 hx hy
    have hcon := finrank_boxProj_initial_concave S (initial (f' + n') (f' + y)) (d := f + x)
      (by omega) (by omega) (by
        have := hex (insert ⟨x, by omega⟩ (initial n (x - 1))) (initial n' y)
        rw [extSet_insert_initial hx0 (by omega), card_insert_initial hx0 (by omega),
          card_initial (by omega), extSet_initial, extSet_initial] at this
        exact this)
    rw [show f + x + 1 = f + (x + 1) by omega, show f + x - 1 = f + (x - 1) by omega] at hcon
    exact hcon
  · intro x y _ _
    exact finrank_boxProj_mono_right _ _ (hsub (by omega))
  · intro x y hx hy0 hy
    have hT := finrank_boxProj_initial_concave
      (S.map (Matrix.transposeLinearEquiv (Fin (f + n)) (Fin (f' + n')) L L).toLinearMap)
      (initial (f + n) (f + x)) (d := f' + y) (by omega) (by omega) (by
        have := hex (initial n x) (insert ⟨y, by omega⟩ (initial n' (y - 1)))
        rw [extSet_insert_initial hy0 (by omega), card_insert_initial hy0 (by omega),
          card_initial (by omega), extSet_initial, extSet_initial] at this
        rw [← finrank_map_boxProj_transpose, ← finrank_map_boxProj_transpose]
        exact this)
    rw [← finrank_map_boxProj_transpose, ← finrank_map_boxProj_transpose,
      ← finrank_map_boxProj_transpose] at hT
    rw [show f' + y + 1 = f' + (y + 1) by omega, show f' + y - 1 = f' + (y - 1) by omega] at hT
    exact hT

/-! ## Steps with slices from a span -/

/-- The step in mode `0` for slices from an arbitrary family. Let `x ∉ I₀`, and suppose that for
every index `t` some tensor of `W` has, on the box `(I₀ ∪ {x}) × I₁ × I₂`, the projection whose
slice at `x` is `M_t` and whose other slices vanish. Then adding `x` to the box raises the
dimension of the projection of `W` by at least the dimension of the span of the `M_t`. -/
theorem finrank_map_boxMask_add_le_span₀ {N₀ N₁ N₂ : ℕ} (W : Submodule L (Tensor N₀ N₁ N₂ L))
    {ι : Type*} (M : ι → Matrix (Fin N₁) (Fin N₂) L) {I₀ : Finset (Fin N₀)}
    (I₁ : Finset (Fin N₁)) (I₂ : Finset (Fin N₂)) {x : Fin N₀} (hx : x ∉ I₀)
    (hW : ∀ t, ∃ T ∈ W, boxMask (insert x I₀) I₁ I₂ T = fun i j o => if i = x then M t j o else 0) :
    finrank L (W.map (boxMask I₀ I₁ I₂)) + finrank L (Submodule.span L (Set.range M)) ≤
      finrank L (W.map (boxMask (insert x I₀) I₁ I₂)) := by
  classical
  let Φ : Matrix (Fin N₁) (Fin N₂) L →ₗ[L] Tensor N₀ N₁ N₂ L :=
    { toFun := fun M i j o => if i = x then M j o else 0
      map_add' := fun M N => by
        funext i j o
        by_cases hi : i = x <;> simp [hi]
      map_smul' := fun c M => by
        funext i j o
        by_cases hi : i = x <;> simp [hi] }
  have hΦ : ∀ M i j o, Φ M i j o = if i = x then M j o else 0 := fun _ _ _ _ => rfl
  rw [← map_map_boxMask W (Finset.subset_insert x I₀) subset_rfl subset_rfl]
  refine finrank_map_add_le_of_slice _ _ _ Φ ?_ ?_ ?_
  · intro M N hMN
    ext j o
    have := congrFun (congrFun (congrFun hMN x) j) o
    simpa [hΦ] using this
  · intro M hM
    refine Submodule.span_induction
      (p := fun M _ => Φ M ∈ W.map (boxMask (insert x I₀) I₁ I₂))
      ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
      (fun c _ _ h => by rw [map_smul]; exact Submodule.smul_mem _ c h) hM
    rintro _ ⟨t, rfl⟩
    obtain ⟨T, hT, hTe⟩ := hW t
    exact ⟨T, hT, hTe⟩
  · intro M
    funext i j o
    simp only [boxMask, transformLin_apply, Tensor.transform_apply, keep, Matrix.diagonal_apply,
      ite_mul, one_mul, zero_mul, hΦ]
    by_cases hi : i = x
    · subst hi
      simp [hx]
    · simp [hi]

/-- The step in mode `1` for slices from an arbitrary family. -/
theorem finrank_map_boxMask_add_le_span₁ {N₀ N₁ N₂ : ℕ} (W : Submodule L (Tensor N₀ N₁ N₂ L))
    {ι : Type*} (M : ι → Matrix (Fin N₀) (Fin N₂) L) (I₀ : Finset (Fin N₀))
    {I₁ : Finset (Fin N₁)} (I₂ : Finset (Fin N₂)) {x : Fin N₁} (hx : x ∉ I₁)
    (hW : ∀ t, ∃ T ∈ W, boxMask I₀ (insert x I₁) I₂ T = fun i j o => if j = x then M t i o else 0) :
    finrank L (W.map (boxMask I₀ I₁ I₂)) + finrank L (Submodule.span L (Set.range M)) ≤
      finrank L (W.map (boxMask I₀ (insert x I₁) I₂)) := by
  classical
  let Φ : Matrix (Fin N₀) (Fin N₂) L →ₗ[L] Tensor N₀ N₁ N₂ L :=
    { toFun := fun M i j o => if j = x then M i o else 0
      map_add' := fun M N => by
        funext i j o
        by_cases hj : j = x <;> simp [hj]
      map_smul' := fun c M => by
        funext i j o
        by_cases hj : j = x <;> simp [hj] }
  have hΦ : ∀ M i j o, Φ M i j o = if j = x then M i o else 0 := fun _ _ _ _ => rfl
  rw [← map_map_boxMask W subset_rfl (Finset.subset_insert x I₁) subset_rfl]
  refine finrank_map_add_le_of_slice _ _ _ Φ ?_ ?_ ?_
  · intro M N hMN
    ext i o
    have := congrFun (congrFun (congrFun hMN i) x) o
    simpa [hΦ] using this
  · intro M hM
    refine Submodule.span_induction
      (p := fun M _ => Φ M ∈ W.map (boxMask I₀ (insert x I₁) I₂))
      ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
      (fun c _ _ h => by rw [map_smul]; exact Submodule.smul_mem _ c h) hM
    rintro _ ⟨t, rfl⟩
    obtain ⟨T, hT, hTe⟩ := hW t
    exact ⟨T, hT, hTe⟩
  · intro M
    funext i j o
    simp only [boxMask, transformLin_apply, Tensor.transform_apply, keep, Matrix.diagonal_apply,
      ite_mul, one_mul, zero_mul, hΦ]
    by_cases hj : j = x
    · subst hj
      simp [hx]
    · simp [hj]

/-- The step in mode `2` for slices from an arbitrary family. -/
theorem finrank_map_boxMask_add_le_span₂ {N₀ N₁ N₂ : ℕ} (W : Submodule L (Tensor N₀ N₁ N₂ L))
    {ι : Type*} (M : ι → Matrix (Fin N₀) (Fin N₁) L) (I₀ : Finset (Fin N₀))
    (I₁ : Finset (Fin N₁)) {I₂ : Finset (Fin N₂)} {x : Fin N₂} (hx : x ∉ I₂)
    (hW : ∀ t, ∃ T ∈ W, boxMask I₀ I₁ (insert x I₂) T = fun i j o => if o = x then M t i j else 0) :
    finrank L (W.map (boxMask I₀ I₁ I₂)) + finrank L (Submodule.span L (Set.range M)) ≤
      finrank L (W.map (boxMask I₀ I₁ (insert x I₂))) := by
  classical
  let Φ : Matrix (Fin N₀) (Fin N₁) L →ₗ[L] Tensor N₀ N₁ N₂ L :=
    { toFun := fun M i j o => if o = x then M i j else 0
      map_add' := fun M N => by
        funext i j o
        by_cases ho : o = x <;> simp [ho]
      map_smul' := fun c M => by
        funext i j o
        by_cases ho : o = x <;> simp [ho] }
  have hΦ : ∀ M i j o, Φ M i j o = if o = x then M i j else 0 := fun _ _ _ _ => rfl
  rw [← map_map_boxMask W subset_rfl subset_rfl (Finset.subset_insert x I₂)]
  refine finrank_map_add_le_of_slice _ _ _ Φ ?_ ?_ ?_
  · intro M N hMN
    ext i j
    have := congrFun (congrFun (congrFun hMN i) j) x
    simpa [hΦ] using this
  · intro M hM
    refine Submodule.span_induction
      (p := fun M _ => Φ M ∈ W.map (boxMask I₀ I₁ (insert x I₂)))
      ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
      (fun c _ _ h => by rw [map_smul]; exact Submodule.smul_mem _ c h) hM
    rintro _ ⟨t, rfl⟩
    obtain ⟨T, hT, hTe⟩ := hW t
    exact ⟨T, hT, hTe⟩
  · intro M
    funext i j o
    simp only [boxMask, transformLin_apply, Tensor.transform_apply, keep, Matrix.diagonal_apply,
      ite_mul, one_mul, zero_mul, hΦ]
    by_cases ho : o = x
    · subst ho
      simp [hx]
    · simp [ho]

end OpenTanuki.Additivity.ExplicitPair.StripBound
