import OpenTanuki.Additivity.ExplicitPair.StripBounds.Tangent
import OpenTanuki.Additivity.ExplicitPair.StripBounds.GenericFlag

/-!
# Strip bounds: boxes of an arbitrary space of tensors and prefixed coordinates

The recurrence of restored images bounds the dimension of a space `W` of tensors through its
projections to boxes of retained coordinates, in the same way as the tangent steps of
`StripBounds/Tangent.lean` bound tangent spaces. This module proves the general step and the
linear algebra of the coordinates it uses.

* Steps (`finrank_map_boxMask_add_le₀` and its companions). Let `W` be a space of tensors of
  format `N₀ × N₁ × N₂`, let `I₀ × I₁ × I₂` be a box and let `x ∉ I₀`. Suppose that for every
  term `h` some tensor of `W` projects on the box `(I₀ ∪ {x}) × I₁ × I₂` to the pure tensor
  `e_x ⊗ v_h ⊗ w_h`, with `v_h` and `w_h` supported in `I₁` and `I₂`. Then adding `x` to the box
  raises the dimension of the projection of `W` by at least the pair rank of the `v_h` and `w_h`.
* Prefixed coordinates. For a vector `u ∈ L^f` and a vector `v ∈ L^n`, the vector
  `(u, v) ∈ L^{f + n}` (`Fin.append`) keeps its first `f` coordinates under the mask of
  `extSet I`, the first `f` coordinates together with the shift of a set `I` of coordinates of
  `v` (`mask_extSet_append`). Retaining the first `a` coordinates of `v` is retaining the first
  `f + a` coordinates of `(u, v)` (`extSet_initial`).
* Truncation (`pairRank_mask_initial_eq`). Masking all but the first `d` coordinates does not
  change the pair rank of the truncated vectors.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki

variable {L : Type*} [Field L]

/-! ## Steps for an arbitrary space of tensors -/

/-- Projecting the projection of a space of tensors to a box onto a smaller box gives the
projection to the smaller box. -/
theorem map_map_boxMask {N₀ N₁ N₂ : ℕ} (W : Submodule L (Tensor N₀ N₁ N₂ L))
    {I₀ J₀ : Finset (Fin N₀)} {I₁ J₁ : Finset (Fin N₁)} {I₂ J₂ : Finset (Fin N₂)} (h₀ : I₀ ⊆ J₀)
    (h₁ : I₁ ⊆ J₁) (h₂ : I₂ ⊆ J₂) :
    (W.map (boxMask J₀ J₁ J₂)).map (boxMask I₀ I₁ I₂) = W.map (boxMask I₀ I₁ I₂) := by
  rw [← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun T => ?_
  simp only [LinearMap.comp_apply, boxMask, transformLin_apply, Tensor.transform_transform,
    keep_mul_keep h₀, keep_mul_keep h₁, keep_mul_keep h₂]

/-- The step in mode `0` for an arbitrary space `W` of tensors. Let `x ∉ I₀`, and suppose that
for every term `h` some tensor of `W` has the projection `e_x ⊗ v_h ⊗ w_h` on the box
`(I₀ ∪ {x}) × I₁ × I₂`, where `v_h` and `w_h` are masked to `I₁` and `I₂`. Then adding `x` to
the box raises the dimension of the projection of `W` by at least the pair rank of the masked
`v_h` and `w_h`. -/
theorem finrank_map_boxMask_add_le₀ {q N₀ N₁ N₂ : ℕ} (W : Submodule L (Tensor N₀ N₁ N₂ L))
    (v : Fin q → Fin N₁ → L) (w : Fin q → Fin N₂ → L) {I₀ : Finset (Fin N₀)}
    (I₁ : Finset (Fin N₁)) (I₂ : Finset (Fin N₂)) {x : Fin N₀} (hx : x ∉ I₀)
    (hW : ∀ h, ∃ T ∈ W, boxMask (insert x I₀) I₁ I₂ T =
      Tensor.pure (Pi.single x 1) (mask I₁ (v h)) (mask I₂ (w h))) :
    finrank L (W.map (boxMask I₀ I₁ I₂)) +
        pairRank (fun h => mask I₁ (v h)) (fun h => mask I₂ (w h)) ≤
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
    rintro _ ⟨h, rfl⟩
    obtain ⟨T, hT, hTe⟩ := hW h
    refine ⟨T, hT, ?_⟩
    rw [hTe]
    funext i j o
    rw [hΦ]
    by_cases hi : i = x
    · subst hi
      simp [Tensor.pure, vecMulVec_apply]
    · simp [Tensor.pure, hi]
  · intro M
    funext i j o
    simp only [boxMask, transformLin_apply, Tensor.transform_apply, keep, Matrix.diagonal_apply,
      ite_mul, one_mul, zero_mul, hΦ]
    by_cases hi : i = x
    · subst hi
      simp [hx]
    · simp [hi]

/-- The step in mode `1` for an arbitrary space `W` of tensors. -/
theorem finrank_map_boxMask_add_le₁ {q N₀ N₁ N₂ : ℕ} (W : Submodule L (Tensor N₀ N₁ N₂ L))
    (u : Fin q → Fin N₀ → L) (w : Fin q → Fin N₂ → L) (I₀ : Finset (Fin N₀))
    {I₁ : Finset (Fin N₁)} (I₂ : Finset (Fin N₂)) {x : Fin N₁} (hx : x ∉ I₁)
    (hW : ∀ h, ∃ T ∈ W, boxMask I₀ (insert x I₁) I₂ T =
      Tensor.pure (mask I₀ (u h)) (Pi.single x 1) (mask I₂ (w h))) :
    finrank L (W.map (boxMask I₀ I₁ I₂)) +
        pairRank (fun h => mask I₀ (u h)) (fun h => mask I₂ (w h)) ≤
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
    rintro _ ⟨h, rfl⟩
    obtain ⟨T, hT, hTe⟩ := hW h
    refine ⟨T, hT, ?_⟩
    rw [hTe]
    funext i j o
    rw [hΦ]
    by_cases hj : j = x
    · subst hj
      simp [Tensor.pure, vecMulVec_apply]
    · simp [Tensor.pure, hj]
  · intro M
    funext i j o
    simp only [boxMask, transformLin_apply, Tensor.transform_apply, keep, Matrix.diagonal_apply,
      ite_mul, one_mul, zero_mul, hΦ]
    by_cases hj : j = x
    · subst hj
      simp [hx]
    · simp [hj]

/-- The step in mode `2` for an arbitrary space `W` of tensors. -/
theorem finrank_map_boxMask_add_le₂ {q N₀ N₁ N₂ : ℕ} (W : Submodule L (Tensor N₀ N₁ N₂ L))
    (u : Fin q → Fin N₀ → L) (v : Fin q → Fin N₁ → L) (I₀ : Finset (Fin N₀))
    (I₁ : Finset (Fin N₁)) {I₂ : Finset (Fin N₂)} {x : Fin N₂} (hx : x ∉ I₂)
    (hW : ∀ h, ∃ T ∈ W, boxMask I₀ I₁ (insert x I₂) T =
      Tensor.pure (mask I₀ (u h)) (mask I₁ (v h)) (Pi.single x 1)) :
    finrank L (W.map (boxMask I₀ I₁ I₂)) +
        pairRank (fun h => mask I₀ (u h)) (fun h => mask I₁ (v h)) ≤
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
    rintro _ ⟨h, rfl⟩
    obtain ⟨T, hT, hTe⟩ := hW h
    refine ⟨T, hT, ?_⟩
    rw [hTe]
    funext i j o
    rw [hΦ]
    by_cases ho : o = x
    · subst ho
      simp [Tensor.pure, vecMulVec_apply]
    · simp [Tensor.pure, ho]
  · intro M
    funext i j o
    simp only [boxMask, transformLin_apply, Tensor.transform_apply, keep, Matrix.diagonal_apply,
      ite_mul, one_mul, zero_mul, hΦ]
    by_cases ho : o = x
    · subst ho
      simp [hx]
    · simp [ho]

/-! ## Prefixed coordinates -/

/-- The coordinates of `L^{f + n}` made of the first `f` coordinates and the shift by `f` of a
set `I` of coordinates of `L^n`. -/
def extSet (f n : ℕ) (I : Finset (Fin n)) : Finset (Fin (f + n)) :=
  initial (f + n) f ∪ I.map (Fin.natAddEmb f)

/-- A coordinate of `L^{f + n}` among the first `f` lies in every `extSet`. -/
theorem castAdd_mem_extSet {f n : ℕ} (I : Finset (Fin n)) (r : Fin f) :
    Fin.castAdd n r ∈ extSet f n I := by
  simp [extSet, initial]

/-- A shifted coordinate lies in `extSet f n I` exactly when the coordinate lies in `I`. -/
theorem natAdd_mem_extSet {f n : ℕ} (I : Finset (Fin n)) (t : Fin n) :
    Fin.natAdd f t ∈ extSet f n I ↔ t ∈ I := by
  simp only [extSet, initial, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.val_natAdd, Finset.mem_map, Fin.natAddEmb_apply]
  constructor
  · rintro (h | ⟨t', ht', e⟩)
    · omega
    · have : t' = t := Fin.ext (by
        have := congrArg Fin.val e
        simp only [Fin.val_natAdd] at this
        omega)
      rwa [← this]
  · intro h
    exact Or.inr ⟨t, h, rfl⟩

/-- Masking `(u, v)` by `extSet f n I` keeps `u` and masks `v` by `I`. -/
theorem mask_extSet_append {f n : ℕ} (I : Finset (Fin n)) (u : Fin f → L) (v : Fin n → L) :
    mask (extSet f n I) (Fin.append u v) = Fin.append u (mask I v) := by
  funext r
  refine Fin.addCases (fun r => ?_) (fun t => ?_) r
  · simp [mask, castAdd_mem_extSet]
  · simp only [mask, natAdd_mem_extSet, Fin.append_right]

/-- Retaining the first `a` coordinates of `v` is retaining the first `f + a` coordinates of
`(u, v)`. -/
theorem extSet_initial (f n a : ℕ) : extSet f n (initial n a) = initial (f + n) (f + a) := by
  ext r
  refine Fin.addCases (fun r => ?_) (fun t => ?_) r
  · simp only [castAdd_mem_extSet, true_iff]
    simp [initial]
    omega
  · rw [natAdd_mem_extSet]
    simp [initial]

/-- The exchange set: retaining the first `a - 1` coordinates and the coordinate `a` of `v` is
retaining the first `f + a - 1` coordinates and the coordinate `f + a` of `(u, v)`. -/
theorem extSet_insert_initial {f n a : ℕ} (ha : 0 < a) (han : a < n) :
    extSet f n (insert ⟨a, han⟩ (initial n (a - 1))) =
      insert ⟨f + a, by omega⟩ (initial (f + n) (f + a - 1)) := by
  ext r
  refine Fin.addCases (fun r => ?_) (fun t => ?_) r
  · simp only [castAdd_mem_extSet, true_iff, Finset.mem_insert, initial, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_castAdd]
    omega
  · rw [natAdd_mem_extSet]
    simp only [Finset.mem_insert, initial, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff, Fin.val_natAdd]
    omega

/-- The exchange set of `Fin n` at `a` has `a` elements. -/
theorem card_insert_initial {n a : ℕ} (ha : 0 < a) (han : a < n) :
    (insert (⟨a, han⟩ : Fin n) (initial n (a - 1))).card = a := by
  rw [Finset.card_insert_of_notMem, card_initial (by omega)]
  · omega
  · simp [initial]

/-- The matrix with the rows of `A` followed by the rows of `B`. -/
def stackRows {f m n : ℕ} (A : Matrix (Fin f) (Fin n) L) (B : Matrix (Fin m) (Fin n) L) :
    Matrix (Fin (f + m)) (Fin n) L :=
  Matrix.of fun r c => Fin.addCases (motive := fun _ => L) (fun i => A i c) (fun i => B i c) r

omit [Field L] in
@[simp] theorem stackRows_castAdd {f m n : ℕ} (A : Matrix (Fin f) (Fin n) L)
    (B : Matrix (Fin m) (Fin n) L) (r : Fin f) (c : Fin n) :
    stackRows A B (Fin.castAdd m r) c = A r c := by
  simp [stackRows]

omit [Field L] in
@[simp] theorem stackRows_natAdd {f m n : ℕ} (A : Matrix (Fin f) (Fin n) L)
    (B : Matrix (Fin m) (Fin n) L) (t : Fin m) (c : Fin n) :
    stackRows A B (Fin.natAdd f t) c = B t c := by
  simp [stackRows]

/-- The stacked matrix maps a vector to the concatenation of the two products. -/
theorem stackRows_mulVec {f m n : ℕ} (A : Matrix (Fin f) (Fin n) L)
    (B : Matrix (Fin m) (Fin n) L) (x : Fin n → L) :
    stackRows A B *ᵥ x = Fin.append (A *ᵥ x) (B *ᵥ x) := by
  funext r
  refine Fin.addCases (fun r => ?_) (fun t => ?_) r
  · rw [Fin.append_left]
    simp [Matrix.mulVec, dotProduct]
  · rw [Fin.append_right]
    simp [Matrix.mulVec, dotProduct]

/-! ## Truncation -/

/-- The first `d` coordinates of a vector of length `N ≥ d`. -/
def truncate {N d : ℕ} (hd : d ≤ N) (v : Fin N → L) : Fin d → L := fun r => v (Fin.castLE hd r)

/-- Masking all coordinates from `d` on does not change the pair rank of the vectors truncated to
their first `d` coordinates. -/
theorem pairRank_mask_initial_eq {q N d b : ℕ} (hd : d ≤ N) (v : Fin q → Fin N → L)
    (w : Fin q → Fin b → L) :
    pairRank (fun h => mask (initial N d) (v h)) w = pairRank (fun h => truncate hd (v h)) w := by
  classical
  let S : Matrix (Fin d) (Fin N) L := Matrix.of fun r c => if c = Fin.castLE hd r then 1 else 0
  let T : Matrix (Fin N) (Fin d) L := Matrix.of fun c r => if c = Fin.castLE hd r then 1 else 0
  have hS : ∀ y : Fin N → L, S *ᵥ y = truncate hd y := by
    intro y
    funext r
    simp [S, truncate, Matrix.mulVec, dotProduct]
  have hTS : ∀ y : Fin N → L, T *ᵥ (S *ᵥ y) = mask (initial N d) y := by
    intro y
    funext c
    rw [hS]
    simp only [T, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      truncate, mask, initial, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hc : (c : ℕ) < d
    · rw [Finset.sum_eq_single ⟨c, hc⟩]
      · simp [hc]
      · intro r _ hr
        have : c ≠ Fin.castLE hd r := fun e => hr (Fin.ext (by simp [e]))
        simp [this]
      · simp
    · simp only [hc, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      have : c ≠ Fin.castLE hd r := fun e => hc (by rw [e]; simp)
      simp [this]
  have hSm : ∀ y : Fin N → L, S *ᵥ mask (initial N d) y = truncate hd y := by
    intro y
    rw [hS]
    funext r
    simp [truncate, mask, initial]
  refine le_antisymm ?_ ?_
  · have := pairRank_mulVec_le T (1 : Matrix (Fin b) (Fin b) L) (fun h => truncate hd (v h)) w
    simp only [Matrix.one_mulVec, ← hS, hTS] at this
    rwa [show (fun h => S *ᵥ v h) = fun h => truncate hd (v h) from funext fun h => hS _] at this
  · have := pairRank_mulVec_le S (1 : Matrix (Fin b) (Fin b) L)
      (fun h => mask (initial N d) (v h)) w
    simp only [Matrix.one_mulVec, hSm] at this
    exact this

/-- Truncating `(A x, B x)` to its first `f + a` coordinates gives the product with the rows of
`A` followed by the first `a` rows of `B`. -/
theorem truncate_stackRows_mulVec {f n a : ℕ} (han : a ≤ n) (A : Matrix (Fin f) (Fin n) L)
    (B : Matrix (Fin n) (Fin n) L) (x : Fin n → L) :
    truncate (Nat.add_le_add_left han f) (stackRows A B *ᵥ x) =
      stackRows A (B.submatrix (Fin.castLE han) id) *ᵥ x := by
  funext r
  refine Fin.addCases (fun r => ?_) (fun t => ?_) r
  · simp only [truncate, stackRows_mulVec]
    have : Fin.castLE (Nat.add_le_add_left han f) (Fin.castAdd a r) = Fin.castAdd n r :=
      Fin.ext rfl
    rw [this, Fin.append_left, Fin.append_left]
  · simp only [truncate, stackRows_mulVec]
    have : Fin.castLE (Nat.add_le_add_left han f) (Fin.natAdd f t) =
        Fin.natAdd f (Fin.castLE han t) := Fin.ext rfl
    rw [this, Fin.append_right, Fin.append_right]
    simp [Matrix.mulVec]

end OpenTanuki.Additivity.ExplicitPair.StripBound
