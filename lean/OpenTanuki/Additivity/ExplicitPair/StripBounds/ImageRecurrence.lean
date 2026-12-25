import OpenTanuki.Additivity.ExplicitPair.StripBounds.ImagePair
import OpenTanuki.Additivity.ExplicitPair.StripBounds.Bridge
import OpenTanuki.Additivity.ExplicitPair.StripBounds.Seeds
import OpenTanuki.Additivity.ExplicitPair.StripBounds.OrdinaryImageCheck
import OpenTanuki.Tensor.FullFrozenDerivative

/-!
# Strip bounds: the recurrence of restored images bounds the frozen derivative

Fix a side `s` and maps `L_i` over the algebraic closure `F` of `ℚ(z)`, of ranks `p_i` and
coranks `f_i = n_i - p_i`, where `n = (12, 12, 13)`. Write `x_{ih}` for the generic core factors
of side `s` and `y_{ih}` for those of the opposite side. Let `W` be the span of the columns of
the frozen derivative of the modified core in the directions of all factors
(`Tensor/FullFrozenDerivative.lean`). This module proves that the recurrence of restored images
with ordinary pair bounds, started from a seed at most `1851 + ∏ f_i - ∏ n_i`, has value at most
`dim W` (`value_ordinaryImageSystem_le_rank_frozenFull`).

**Coordinates.** In each mode `i` choose an `f_i × n_i` matrix `Φ_i` of full row rank with
`Φ_i L_i = 0`, a quotient by the image `E_i` of `L_i`, and an `n_i × n_i` matrix `Γ_i` over `ℚ`.
The vector `v ∈ F^{n_i}` gets the coordinates `Z_i v = (Φ_i v, Γ_i v) ∈ F^{f_i + n_i}`. At the
state `c = (c_0, c_1, c_2)` the box retains the first `f_i + c_i` coordinates of mode `i`, and
`U(c)` is the dimension of the projection of `Z W` to this box.

**Seed.** At `c = 0` the box sees `Φ_i v` only. The columns of the opposite factors lie in
`E_0 ⊗ x_{1h} ⊗ x_{2h}` and its companions and vanish there, while the column of the coordinate
`d` of `x_{0h}` becomes `Φ_0 e_d ⊗ Φ_1 x_{1h} ⊗ Φ_2 x_{2h}`, because `Φ_1 L_1 = 0` and
`Φ_2 L_2 = 0`. Hence the projection contains the tangent space at the projected core, and
`U(0) ≥ 1851 + ∏ f_i - ∏ n_i` by the projected tangent seed.

**Steps.** Choose `Γ_i` such that its first `p_i` rows are independent on `E_i`. For `c_0 < p_0`
there is `e ∈ E_0` with `Γ_0 e` equal to the unit vector `e_{c_0}` in its first `p_0`
coordinates. The tensors `e ⊗ x_{1h} ⊗ x_{2h}` lie in `W`, and on the box of `c + e_0` they project
to `e_{f_0 + c_0} ⊗ Z_1 x_{1h} ⊗ Z_2 x_{2h}`. So the step from `c` to `c + e_0` gains at least the
pair rank of the vectors `Z_1 x_{1h}` and `Z_2 x_{2h}` restricted to the box, and similarly in the
two other modes.

**Tables.** Choose `Γ` generic over `ℚ` (`exists_relative_flags`). Then the pair ranks of the
boxes are nondecreasing and concave in the numbers of restored directions, so the closed tables
of the recurrence stay below them as soon as the base pair bounds do. The base bounds are the
ordinary pair tests, which bound the pair ranks by `ordinary_le_pairRank_stackRows`.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki OpenTanuki.Additivity.ExplicitPair.ProfileCheck

variable {L : Type*} [Field L]

/-! ## Linear algebra -/

/-- The rows of a matrix are linearly independent exactly when no nonzero row vector multiplies
it to zero. -/
theorem linearIndependent_row_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) L) :
    LinearIndependent L M.row ↔ ∀ g : Fin m → L, g ᵥ* M = 0 → g = 0 := by
  rw [Fintype.linearIndependent_iff]
  have hsum : ∀ g : Fin m → L, ∑ i, g i • M.row i = g ᵥ* M := by
    intro g
    funext c
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row]
  constructor
  · intro h g hg
    funext i
    exact h g (by rw [hsum]; exact hg) i
  · intro h g hg i
    rw [hsum] at hg
    rw [h g hg]
    rfl

/-- A row vector times a stacked matrix. -/
theorem vecMul_stackRows {f a n : ℕ} (A : Matrix (Fin f) (Fin n) L) (B : Matrix (Fin a) (Fin n) L)
    (g : Fin (f + a) → L) :
    g ᵥ* stackRows A B = (g ∘ Fin.castAdd a) ᵥ* A + (g ∘ Fin.natAdd f) ᵥ* B := by
  funext c
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_add]

/-- A stacked matrix has full row rank when the rows of `A` are independent, `A M = 0` and the
rows of `B M` are independent. -/
theorem le_rank_stackRows {f a n m : ℕ} (A : Matrix (Fin f) (Fin n) L)
    (B : Matrix (Fin a) (Fin n) L) (M : Matrix (Fin n) (Fin m) L) (hA : f ≤ A.rank)
    (hAM : A * M = 0) (hBM : a ≤ (B * M).rank) : f + a ≤ (stackRows A B).rank := by
  have hli : LinearIndependent L (stackRows A B).row := by
    rw [linearIndependent_row_iff]
    intro g hg
    have hAi := (linearIndependent_row_iff A).mp (linearIndependent_row_of_le_rank A hA)
    have hBi := (linearIndependent_row_iff (B * M)).mp
      (linearIndependent_row_of_le_rank (B * M) hBM)
    rw [vecMul_stackRows] at hg
    have h2 : g ∘ Fin.natAdd f = 0 := by
      refine hBi _ ?_
      have e1 : ((g ∘ Fin.castAdd a) ᵥ* A + (g ∘ Fin.natAdd f) ᵥ* B) ᵥ* M =
          (g ∘ Fin.natAdd f) ᵥ* (B * M) := by
        rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hAM,
          Matrix.vecMul_zero, zero_add]
      rw [← e1, hg, Matrix.zero_vecMul]
    have h1 : g ∘ Fin.castAdd a = 0 := by
      refine hAi _ ?_
      rw [h2, Matrix.zero_vecMul, add_zero] at hg
      exact hg
    funext r
    refine Fin.addCases (fun r => ?_) (fun t => ?_) r
    · exact congrFun h1 r
    · exact congrFun h2 t
  rw [hli.rank_matrix, Fintype.card_fin]

/-- A square matrix `A` of rank `ρ` has a left annihilator of full row rank `n - ρ`. -/
theorem exists_left_annihilator {n : ℕ} (A : Matrix (Fin n) (Fin n) L) :
    ∃ Φ : Matrix (Fin (n - A.rank)) (Fin n) L, n - A.rank ≤ Φ.rank ∧ Φ * A = 0 := by
  classical
  have hK : finrank L (LinearMap.ker Aᵀ.mulVecLin) = n - A.rank := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    have h2 : finrank L (LinearMap.range Aᵀ.mulVecLin) = A.rank := by
      rw [← Matrix.rank_transpose]
      rfl
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  let b := Module.finBasisOfFinrankEq L _ hK
  refine ⟨Matrix.of fun r c => (b r : Fin n → L) c, ?_, ?_⟩
  · have hli0 : LinearIndependent L ((LinearMap.ker Aᵀ.mulVecLin).subtype ∘ b) :=
      b.linearIndependent.map' (LinearMap.ker Aᵀ.mulVecLin).subtype (Submodule.ker_subtype _)
    have hli : LinearIndependent L (Matrix.of fun r c => (b r : Fin n → L) c).row := hli0
    rw [hli.rank_matrix, Fintype.card_fin]
  · ext r c
    have hb := (b r).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb
    have := congrFun hb c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at this
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-! ## Closure with prefixed coordinates -/

/-- The closure bound for prefixed coordinates. Let `V_h ∈ L^{f + n}` and `V'_h ∈ L^{f' + n'}` be
such that the pair rank with the first `f` and `f'` coordinates and the shifts of sets `I` and `J`
retained depends only on `|I|` and `|J|`. Let `u(x, y)` be the pair rank with the first `f + x`
and `f' + y` coordinates retained. Then the closure of every table `t ≤ u` on
`{0, …, A} × {0, …, B}` stays below `u`, for `A ≤ n` and `B ≤ n'`. -/
theorem closeTable_le_pairRank_extSet {q f n f' n' A B : ℕ} (V : Fin q → Fin (f + n) → L)
    (V' : Fin q → Fin (f' + n') → L) (hA : A ≤ n) (hB : B ≤ n')
    (hex : ∀ (I : Finset (Fin n)) (J : Finset (Fin n')),
      pairRank (fun h => mask (extSet f n I) (V h)) (fun h => mask (extSet f' n' J) (V' h)) =
        pairRank (fun h => mask (extSet f n (initial n I.card)) (V h))
          (fun h => mask (extSet f' n' (initial n' J.card)) (V' h)))
    (t : ℕ → ℕ → ℕ)
    (ht : ∀ x < A + 1, ∀ y < B + 1, t x y ≤
      pairRank (fun h => mask (initial (f + n) (f + x)) (V h))
        (fun h => mask (initial (f' + n') (f' + y)) (V' h))) :
    ∀ x < A + 1, ∀ y < B + 1, closeTable (A + 1) (B + 1) t x y ≤
      pairRank (fun h => mask (initial (f + n) (f + x)) (V h))
        (fun h => mask (initial (f' + n') (f' + y)) (V' h)) := by
  classical
  have hsub : ∀ {m x y : ℕ}, x ≤ y → initial m x ⊆ initial m y := by
    intro m x y hxy a ha
    simp only [initial, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    omega
  refine closeTable_le_of_concave ht ?_ ?_ ?_ ?_
  · intro x y _ _
    exact pairRank_mask_mono _ _ (hsub (by omega))
  · intro x y hx0 hx hy
    have hcon := pairRank_initial_concave V
      (fun h => mask (initial (f' + n') (f' + y)) (V' h)) (d := f + x) (by omega) (by omega)
      (by
        have := hex (insert ⟨x, by omega⟩ (initial n (x - 1))) (initial n' y)
        rw [extSet_insert_initial hx0 (by omega), card_insert_initial hx0 (by omega),
          card_initial (by omega), extSet_initial, extSet_initial] at this
        exact this)
    rw [show f + x + 1 = f + (x + 1) by omega, show f + x - 1 = f + (x - 1) by omega] at hcon
    exact hcon
  · intro x y _ _
    rw [pairRank_comm, pairRank_comm (fun h => mask (initial (f + n) (f + x)) (V h))]
    exact pairRank_mask_mono _ _ (hsub (by omega))
  · intro x y hx hy0 hy
    have hcon := pairRank_initial_concave V'
      (fun h => mask (initial (f + n) (f + x)) (V h)) (d := f' + y) (by omega) (by omega)
      (by
        have := hex (initial n x) (insert ⟨y, by omega⟩ (initial n' (y - 1)))
        rw [extSet_insert_initial hy0 (by omega), card_insert_initial hy0 (by omega),
          card_initial (by omega), extSet_initial, extSet_initial] at this
        rw [pairRank_comm, this, pairRank_comm])
    rw [show f' + y + 1 = f' + (y + 1) by omega, show f' + y - 1 = f' + (y - 1) by omega] at hcon
    rw [pairRank_comm, pairRank_comm (fun h => mask (initial (f + n) (f + x)) (V h))
      (fun h => mask (initial (f' + n') (f' + (y - 1))) (V' h)),
      pairRank_comm (fun h => mask (initial (f + n) (f + x)) (V h))]
    exact hcon

/-! ## Coordinates of a mode -/

/-- The unit vectors of the restored directions. Let `Φ A = 0`, and suppose the first `p` rows of
`G` times `A` have rank `p`. Then for every `c < p` some vector `A v` of the image of `A` has the
coordinates `(Φ A v, G A v)` equal to the unit vector `e_{f + c}` in the first `f + c + 1`
coordinates. -/
theorem exists_mask_stackRows_eq_single {f n p : ℕ} (Φ : Matrix (Fin f) (Fin n) L)
    (G : Matrix (Fin n) (Fin n) L) (A : Matrix (Fin n) (Fin n) L) (hp : p ≤ n) (hΦA : Φ * A = 0)
    (hG : p ≤ (G.submatrix (Fin.castLE hp) id * A).rank) {c : ℕ} (hc : c < p) :
    ∃ v : Fin n → L, mask (initial (f + n) (f + (c + 1))) (stackRows Φ G *ᵥ (A *ᵥ v)) =
      Pi.single ⟨f + c, by omega⟩ 1 := by
  classical
  set C := G.submatrix (Fin.castLE hp) id * A
  have hsurj : Function.Surjective C.mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    exact le_antisymm C.rank_le_height hG
  obtain ⟨v, hv⟩ := hsurj (Pi.single ⟨c, hc⟩ 1)
  refine ⟨v, ?_⟩
  rw [← extSet_initial, stackRows_mulVec, mask_extSet_append]
  have hΦ : Φ *ᵥ (A *ᵥ v) = 0 := by rw [Matrix.mulVec_mulVec, hΦA, Matrix.zero_mulVec]
  have hG' : mask (initial n (c + 1)) (G *ᵥ (A *ᵥ v)) = Pi.single ⟨c, by omega⟩ 1 := by
    funext t
    simp only [mask, initial, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ht : (t : ℕ) < c + 1
    · simp only [ht, ↓reduceIte]
      have h1 : (G *ᵥ (A *ᵥ v)) t = (C *ᵥ v) ⟨t, by omega⟩ := by
        simp only [C, Matrix.mulVec_mulVec]
        rfl
      rw [h1, hv]
      by_cases htc : (t : ℕ) = c
      · rw [show (⟨t, by omega⟩ : Fin p) = ⟨c, hc⟩ from Fin.ext htc, Pi.single_eq_same,
          show t = ⟨c, by omega⟩ from Fin.ext htc, Pi.single_eq_same]
      · have h2 : (⟨t, by omega⟩ : Fin p) ≠ ⟨c, hc⟩ := fun e => htc (by simpa using e)
        have h3 : t ≠ ⟨c, by omega⟩ := fun e => htc (by simp [e])
        rw [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]
    · simp only [ht, ↓reduceIte]
      have h3 : t ≠ ⟨c, by omega⟩ := fun e => ht (by rw [e]; simp)
      rw [Pi.single_eq_of_ne h3]
  rw [hΦ, hG']
  funext r
  refine Fin.addCases (fun r => ?_) (fun t => ?_) r
  · rw [Fin.append_left]
    have : Fin.castAdd n r ≠ ⟨f + c, by omega⟩ := by
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    rw [Pi.single_eq_of_ne this]
    rfl
  · rw [Fin.append_right]
    by_cases htc : (t : ℕ) = c
    · have h1 : t = ⟨c, by omega⟩ := Fin.ext htc
      have h2 : Fin.natAdd f t = ⟨f + c, by omega⟩ := Fin.ext (by simp [htc])
      rw [h2, Pi.single_eq_same, h1, Pi.single_eq_same]
    · have h1 : t ≠ ⟨c, by omega⟩ := fun e => htc (by simp [e])
      have h2 : Fin.natAdd f t ≠ ⟨f + c, by omega⟩ := by
        intro e
        have := congrArg Fin.val e
        simp at this
        omega
      rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]

/-- The rows of `Φ` followed by the first `a ≤ p` rows of `G` have full row rank, if `Φ` has full
row rank, `Φ A = 0` and the first `p` rows of `G` times `A` have rank `p`. -/
theorem le_rank_stackRows_submatrix {f n p a : ℕ} (Φ : Matrix (Fin f) (Fin n) L)
    (G : Matrix (Fin n) (Fin n) L) (A : Matrix (Fin n) (Fin n) L) (hp : p ≤ n) (ha : a ≤ p)
    (hΦ : f ≤ Φ.rank) (hΦA : Φ * A = 0) (hG : p ≤ (G.submatrix (Fin.castLE hp) id * A).rank) :
    f + a ≤ (stackRows Φ (G.submatrix (Fin.castLE (ha.trans hp)) id)).rank := by
  refine le_rank_stackRows Φ _ A hΦ hΦA ?_
  have hli := linearIndependent_row_of_le_rank _ hG
  have : (G.submatrix (Fin.castLE (ha.trans hp)) id * A).row =
      (G.submatrix (Fin.castLE hp) id * A).row ∘ Fin.castLE ha := by
    funext t c
    rfl
  have hli' : LinearIndependent L (G.submatrix (Fin.castLE (ha.trans hp)) id * A).row := by
    rw [this]
    exact hli.comp _ (Fin.castLE_injective ha)
  rw [hli'.rank_matrix, Fintype.card_fin]

/-! ## The explicit pair -/

/-- A pure tensor with a zero factor in the middle is zero. -/
theorem pure_zero_mid {m n k : ℕ} (a : Fin m → L) (c : Fin k → L) :
    Tensor.pure a (0 : Fin n → L) c = 0 := by
  funext i j o
  simp [Tensor.pure]

/-- A pure tensor with a zero first factor is zero. -/
theorem pure_zero_left {m n k : ℕ} (b : Fin n → L) (c : Fin k → L) :
    Tensor.pure (0 : Fin m → L) b c = 0 := by
  funext i j o
  simp [Tensor.pure]

/-- A pure tensor with a zero last factor is zero. -/
theorem pure_zero_right {m n k : ℕ} (a : Fin m → L) (b : Fin n → L) :
    Tensor.pure a b (0 : Fin k → L) = 0 := by
  funext i j o
  simp [Tensor.pure]

/-- Keeping the first `f` coordinates of `(Φ v, G v)` is `Φ v` followed by zeros. -/
theorem keep_mul_stackRows {f n : ℕ} (Φ : Matrix (Fin f) (Fin n) L) (G : Matrix (Fin n) (Fin n) L) :
    keep (initial (f + n) f) * stackRows Φ G = stackRows 1 0 * Φ := by
  ext r c
  refine Fin.addCases (fun r => ?_) (fun t => ?_) r
  · rw [keep, Matrix.diagonal_mul, Matrix.mul_apply]
    simp [initial, Matrix.one_apply]
  · rw [keep, Matrix.diagonal_mul, Matrix.mul_apply]
    simp [initial]

/-- The matrix `(1; 0)` has the left inverse `(1, 0)`. -/
theorem stackRows_one_zero_transpose_mul {f n : ℕ} :
    (stackRows (1 : Matrix (Fin f) (Fin f) L) (0 : Matrix (Fin n) (Fin f) L))ᵀ *
      stackRows (1 : Matrix (Fin f) (Fin f) L) (0 : Matrix (Fin n) (Fin f) L) = 1 := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp [Matrix.one_apply, eq_comm]

/-- The seed of the recurrence of restored images. Let `L_i` be maps over the algebraic closure
`F` of `ℚ(z)`, let `Φ_i` be `f_i × n_i` matrices of full row rank with `Φ_i L_i = 0`, and let
`G_i` be `n_i × n_i` matrices. Let `W` be the span of the columns of the frozen derivative of the
generic modified core of side `s` in the directions of all factors. Then the projection of
`(Φ ⊕ G) W` to the box of the first `f_i` coordinates has dimension at least
`1851 + f_0 f_1 f_2 - 12 · 12 · 13`. -/
theorem tangentSeed_le_finrank_map_boxMask (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    {f : Fin 3 → ℕ} (Φ : (i : Fin 3) → Matrix (Fin (f i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    (G : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    (hΦ : ∀ i, f i ≤ (Φ i).rank) (hΦL : ∀ i, Φ i * L i = 0) :
    1851 + f 0 * f 1 * f 2 - 12 * 12 * 13 ≤ finrank Explicit.GenericField
      (((frozenSpan (Explicit.genericParams.x s) (Explicit.genericParams.x (opp s)) L).map
        (transformLin (stackRows (Φ 0) (G 0)) (stackRows (Φ 1) (G 1))
          (stackRows (Φ 2) (G 2)))).map
        (boxMask (initial (f 0 + explicitShape.n 0) (f 0)) (initial (f 1 + explicitShape.n 1) (f 1))
          (initial (f 2 + explicitShape.n 2) (f 2)))) := by
  set x := Explicit.genericParams.x s
  set y := Explicit.genericParams.x (opp s)
  set W := frozenSpan x y L
  let Incl : (i : Fin 3) → Matrix (Fin (f i + explicitShape.n i)) (Fin (f i))
      Explicit.GenericField := fun i => stackRows 1 0
  have hcomp : (boxMask (initial (f 0 + explicitShape.n 0) (f 0))
      (initial (f 1 + explicitShape.n 1) (f 1)) (initial (f 2 + explicitShape.n 2) (f 2))).comp
        (transformLin (stackRows (Φ 0) (G 0)) (stackRows (Φ 1) (G 1)) (stackRows (Φ 2) (G 2))) =
      (transformLin (Incl 0) (Incl 1) (Incl 2)).comp (transformLin (Φ 0) (Φ 1) (Φ 2)) := by
    refine LinearMap.ext fun T => ?_
    simp only [LinearMap.comp_apply, boxMask, transformLin_apply, Tensor.transform_transform,
      keep_mul_stackRows, Incl]
  have hinj : Function.Injective (transformLin (Incl 0) (Incl 1) (Incl 2)) := by
    intro T T' e
    have := congrArg (transformLin (Incl 0)ᵀ (Incl 1)ᵀ (Incl 2)ᵀ) e
    simpa only [transformLin_apply, Tensor.transform_transform, Incl,
      stackRows_one_zero_transpose_mul, Tensor.transform_one] using this
  have hsurj : ∀ i, Function.Surjective (Φ i).mulVec := fun i => by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    exact le_antisymm (Φ i).rank_le_height (hΦ i)
  have hkill : ∀ i (v : Fin (explicitShape.n i) → Explicit.GenericField),
      Φ i *ᵥ (L i *ᵥ v) = 0 := fun i v => by
    rw [Matrix.mulVec_mulVec, hΦL, Matrix.zero_mulVec]
  have hcp : cpTangent (fun h => Φ 0 *ᵥ x 0 h) (fun h => Φ 1 *ᵥ x 1 h) (fun h => Φ 2 *ᵥ x 2 h) ≤
      W.map (transformLin (Φ 0) (Φ 1) (Φ 2)) := by
    rw [cpTangent, Submodule.span_le]
    rintro _ ((⟨⟨h, e⟩, rfl⟩ | ⟨⟨h, e⟩, rfl⟩) | ⟨⟨h, e⟩, rfl⟩)
    · obtain ⟨e', rfl⟩ := hsurj 0 e
      refine ⟨_, pure_add_mem_frozenSpan₀ x y L h e', ?_⟩
      simp only [map_add, transformLin_apply, Tensor.transform_pure, hkill, pure_zero_mid,
        pure_zero_right, add_zero]
    · obtain ⟨e', rfl⟩ := hsurj 1 e
      refine ⟨_, pure_add_mem_frozenSpan₁ x y L h e', ?_⟩
      simp only [map_add, transformLin_apply, Tensor.transform_pure, hkill, pure_zero_left,
        pure_zero_right, add_zero]
    · obtain ⟨e', rfl⟩ := hsurj 2 e
      refine ⟨_, pure_add_mem_frozenSpan₂ x y L h e', ?_⟩
      simp only [map_add, transformLin_apply, Tensor.transform_pure, hkill, pure_zero_left,
        pure_zero_mid, add_zero]
  calc 1851 + f 0 * f 1 * f 2 - 12 * 12 * 13 ≤ finrank Explicit.GenericField
        (cpTangent (fun h => Φ 0 *ᵥ x 0 h) (fun h => Φ 1 *ᵥ x 1 h) (fun h => Φ 2 *ᵥ x 2 h)) :=
        tangentSeed_le_finrank_cpTangent s (Φ 0) (Φ 1) (Φ 2) (hΦ 0) (hΦ 1) (hΦ 2)
    _ = finrank Explicit.GenericField ((cpTangent (fun h => Φ 0 *ᵥ x 0 h)
          (fun h => Φ 1 *ᵥ x 1 h) (fun h => Φ 2 *ᵥ x 2 h)).map
            (transformLin (Incl 0) (Incl 1) (Incl 2))) :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _))
    _ ≤ finrank Explicit.GenericField ((W.map (transformLin (Φ 0) (Φ 1) (Φ 2))).map
          (transformLin (Incl 0) (Incl 1) (Incl 2))) :=
        Submodule.finrank_mono (Submodule.map_mono hcp)
    _ = _ := by rw [← Submodule.map_comp, ← Submodule.map_comp, hcomp]

/-- The recurrence of restored images bounds the frozen derivative. Let `L_i` be maps over the
algebraic closure `F` of `ℚ(z)`, with the profile `p = (rank L_0, rank L_1, rank L_2)`. Then for
every seed `v₀` at most `1851 + ∏ f_i - ∏ n_i`, the recurrence of restored images of `p` with
ordinary pair bounds has value at most the rank of the frozen derivative of the generic modified
core of side `s` in the directions of all factors. -/
theorem value_ordinaryImageSystem_le_rank_frozenFull (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    {v₀ : ℕ} (hv₀ : v₀ ≤ tangentSeed ((L 0).rank, (L 1).rank, (L 2).rank)) :
    (ordinaryImageSystem ((L 0).rank, (L 1).rank, (L 2).rank) v₀).value ≤
      (frozenFull (Explicit.genericParams.x s) (Explicit.genericParams.x (opp s)) L).rank := by
  classical
  set p : Profile := ((L 0).rank, (L 1).rank, (L 2).rank) with hp
  set x := Explicit.genericParams.x s with hx
  set y := Explicit.genericParams.x (opp s) with hy
  have hrank : ∀ i, (L i).rank ≤ explicitShape.n i := fun i => (L i).rank_le_height
  let f : Fin 3 → ℕ := fun i => explicitShape.n i - (L i).rank
  obtain ⟨Φ, hΦrank, hΦL⟩ : ∃ Φ : (i : Fin 3) → Matrix (Fin (f i)) (Fin (explicitShape.n i))
      Explicit.GenericField, (∀ i, f i ≤ (Φ i).rank) ∧ ∀ i, Φ i * L i = 0 := by
    choose Φ h1 h2 using fun i => exists_left_annihilator (L i)
    exact ⟨Φ, h1, h2⟩
  obtain ⟨Γ, hΓ, hex⟩ := exists_relative_flags (k := ℚ) x Φ L (p := fun i => (L i).rank) hrank
    (fun i => le_rfl)
  let G : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField := fun i => (Γ i).map (algebraMap ℚ Explicit.GenericField)
  let Z : (i : Fin 3) → Matrix (Fin (f i + explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField := fun i => stackRows (Φ i) (G i)
  let z : (i : Fin 3) → Fin explicitShape.q → Fin (f i + explicitShape.n i) →
      Explicit.GenericField := fun i h => Z i *ᵥ x i h
  let W := frozenSpan x y L
  let W' := W.map (transformLin (Z 0) (Z 1) (Z 2))
  let U : ℕ → ℕ → ℕ → ℕ := fun c₀ c₁ c₂ => finrank Explicit.GenericField
    (W'.map (boxMask (initial (f 0 + explicitShape.n 0) (f 0 + c₀))
      (initial (f 1 + explicitShape.n 1) (f 1 + c₁)) (initial (f 2 + explicitShape.n 2) (f 2 + c₂))))
  let T : (j k : Fin 3) → ℕ → ℕ → ℕ := fun j k a b =>
    pairRank (fun h => mask (initial (f j + explicitShape.n j) (f j + a)) (z j h))
      (fun h => mask (initial (f k + explicitShape.n k) (f k + b)) (z k h))
  set S := ordinaryImageSystem p v₀ with hS
  have hnodes : ∀ i, S.nodes i = List.range (p.get i + 1) := fun i => rfl
  have hsize : ∀ i, S.size i = p.get i + 1 := fun i => by
    rw [StripSystem.size, hnodes, List.length_range]
  have hnode : ∀ i c, c < p.get i + 1 → S.node i c = c := fun i c hc =>
    node_of_nodes S (hnodes i) hc
  have hlen : ∀ i c, c + 1 < p.get i + 1 → S.len i (c + 1) = 1 := fun i c hc =>
    len_of_nodes S (hnodes i) hc
  have hget : ∀ i : Fin 3, p.get i.val = (L i).rank := by
    intro i
    fin_cases i <;> rfl
  have hwidth : ∀ i : Fin 3, width i.val = explicitShape.n i := by
    intro i
    fin_cases i <;> rfl
  have hcorank : ∀ i : Fin 3, corank p i.val = f i := by
    intro i
    fin_cases i <;> rfl
  -- The closed tables stay below the true pair ranks.
  have htable : ∀ j k : Fin 3, j ≠ k → ∀ t : ℕ → ℕ → ℕ,
      (∀ a < (L j).rank + 1, ∀ b < (L k).rank + 1, t a b = ordinaryImagePair p j.val k.val a b) →
      ∀ a < (L j).rank + 1, ∀ b < (L k).rank + 1,
        closeTable ((L j).rank + 1) ((L k).rank + 1) t a b ≤ T j k a b := by
    intro j k hjk t ht
    refine closeTable_le_pairRank_extSet (z j) (z k) (hrank j) (hrank k) ?_ t ?_
    · intro I J
      have := hex j k hjk I J
      simp only [z, Z, stackRows_mulVec, mask_extSet_append]
      exact this
    · intro a ha b hb
      rw [ht a ha b hb]
      have ha' : a ≤ (L j).rank := Nat.lt_succ_iff.mp ha
      have hb' : b ≤ (L k).rank := Nat.lt_succ_iff.mp hb
      have hRj := le_rank_stackRows_submatrix (Φ j) (G j) (L j) (hrank j) ha' (hΦrank j) (hΦL j)
        (hΓ j)
      have hRk := le_rank_stackRows_submatrix (Φ k) (G k) (L k) (hrank k) hb' (hΦrank k) (hΦL k)
        (hΓ k)
      have key := ordinary_le_pairRank_stackRows s hjk (Φ j) (Φ k) (Γ j) (Γ k)
        (ha'.trans (hrank j)) (hb'.trans (hrank k)) hRj hRk
      have e1 : ordinaryImagePair p j.val k.val a b =
          ordinary 53 (explicitShape.n j) (explicitShape.n k) (f j + a) (f k + b)
            (f j * (explicitShape.n j - (f j + a)) + f k * (explicitShape.n k - (f k + b))) := by
        unfold ordinaryImagePair
        rw [hwidth, hwidth, hcorank, hcorank, hget, hget]
        have e2 : explicitShape.n j - (f j + a) = (L j).rank - a := by
          have := hrank j
          simp only [f]
          omega
        have e3 : explicitShape.n k - (f k + b) = (L k).rank - b := by
          have := hrank k
          simp only [f]
          omega
        rw [e2, e3]
        rfl
      rw [e1]
      exact key
  -- The seeds.
  have hseed : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ < S.size 1 → c₂ < S.size 2 →
      S.seed (S.node 0 c₀) (S.node 1 c₁) (S.node 2 c₂) ≤ U c₀ c₁ c₂ := by
    intro c₀ c₁ c₂ h₀ h₁ h₂
    rw [hsize] at h₀ h₁ h₂
    rw [hnode 0 c₀ h₀, hnode 1 c₁ h₁, hnode 2 c₂ h₂]
    show (if c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 then v₀ else 0) ≤ U c₀ c₁ c₂
    split_ifs with hc
    · obtain ⟨rfl, rfl, rfl⟩ := hc
      refine hv₀.trans ?_
      have key := tangentSeed_le_finrank_map_boxMask s L Φ G hΦrank hΦL
      have e : tangentSeed p = 1851 + f 0 * f 1 * f 2 - 12 * 12 * 13 := rfl
      rw [e]
      simpa only [U, W', W, Z, Nat.add_zero] using key
    · exact Nat.zero_le _
  -- The steps.
  have hstep₀ : ∀ c₀ c₁ c₂, c₀ + 1 < S.size 0 → c₁ < S.size 1 → c₂ < S.size 2 →
      U c₀ c₁ c₂ + S.len 0 (c₀ + 1) * S.table 0 c₁ c₂ ≤ U (c₀ + 1) c₁ c₂ := by
    intro c₀ c₁ c₂ h₀ h₁ h₂
    rw [hsize] at h₀ h₁ h₂
    rw [hlen 0 c₀ h₀, one_mul]
    have htab : S.table 0 c₁ c₂ ≤ T 1 2 c₁ c₂ := by
      have := htable 1 2 (by decide) (S.base 0) (fun a ha b hb => by
        show S.pair (otherFst 0) (otherSnd 0) (S.node (otherFst 0) a) (S.node (otherSnd 0) b) = _
        rw [show otherFst 0 = 1 from rfl, show otherSnd 0 = 2 from rfl, hnode 1 a ha,
          hnode 2 b hb]
        rfl) c₁ h₁ c₂ h₂
      simp only [StripSystem.table, otherFst, otherSnd, hsize]
      exact this
    refine (Nat.add_le_add_left htab _).trans ?_
    have hc₀ : c₀ < (L 0).rank := by
      have := hget 0
      simp only [Fin.val_zero] at this
      omega
    obtain ⟨v, hv⟩ := exists_mask_stackRows_eq_single (Φ 0) (G 0) (L 0) (hrank 0) (hΦL 0) (hΓ 0)
      hc₀
    have hlt : f 0 + c₀ < f 0 + explicitShape.n 0 := by
      have := hrank 0
      omega
    have key := finrank_map_boxMask_add_le₀ W' (z 1) (z 2)
      (initial (f 1 + explicitShape.n 1) (f 1 + c₁)) (initial (f 2 + explicitShape.n 2) (f 2 + c₂))
      (notMem_initial hlt) (fun h => ⟨transformLin (Z 0) (Z 1) (Z 2)
        (Tensor.pure (L 0 *ᵥ v) (x 1 h) (x 2 h)),
        Submodule.mem_map_of_mem (pure_mulVec_mem_frozenSpan₀ x y L h v), by
          rw [transformLin_apply, Tensor.transform_pure, boxMask_pure, insert_initial hlt,
            show f 0 + c₀ + 1 = f 0 + (c₀ + 1) by omega]
          simp only [Z] at hv ⊢
          rw [hv]⟩)
    rw [insert_initial hlt, show f 0 + c₀ + 1 = f 0 + (c₀ + 1) by omega] at key
    exact key
  have hstep₁ : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ + 1 < S.size 1 → c₂ < S.size 2 →
      U c₀ c₁ c₂ + S.len 1 (c₁ + 1) * S.table 1 c₀ c₂ ≤ U c₀ (c₁ + 1) c₂ := by
    intro c₀ c₁ c₂ h₀ h₁ h₂
    rw [hsize] at h₀ h₁ h₂
    rw [hlen 1 c₁ h₁, one_mul]
    have htab : S.table 1 c₀ c₂ ≤ T 0 2 c₀ c₂ := by
      have := htable 0 2 (by decide) (S.base 1) (fun a ha b hb => by
        show S.pair (otherFst 1) (otherSnd 1) (S.node (otherFst 1) a) (S.node (otherSnd 1) b) = _
        rw [show otherFst 1 = 0 from rfl, show otherSnd 1 = 2 from rfl, hnode 0 a ha,
          hnode 2 b hb]
        rfl) c₀ h₀ c₂ h₂
      simp only [StripSystem.table, otherFst, otherSnd, hsize]
      exact this
    refine (Nat.add_le_add_left htab _).trans ?_
    have hc₁ : c₁ < (L 1).rank := by
      have := hget 1
      simp only [Fin.val_one] at this
      omega
    obtain ⟨v, hv⟩ := exists_mask_stackRows_eq_single (Φ 1) (G 1) (L 1) (hrank 1) (hΦL 1) (hΓ 1)
      hc₁
    have hlt : f 1 + c₁ < f 1 + explicitShape.n 1 := by
      have := hrank 1
      omega
    have key := finrank_map_boxMask_add_le₁ W' (z 0) (z 2)
      (initial (f 0 + explicitShape.n 0) (f 0 + c₀)) (initial (f 2 + explicitShape.n 2) (f 2 + c₂))
      (notMem_initial hlt) (fun h => ⟨transformLin (Z 0) (Z 1) (Z 2)
        (Tensor.pure (x 0 h) (L 1 *ᵥ v) (x 2 h)),
        Submodule.mem_map_of_mem (pure_mulVec_mem_frozenSpan₁ x y L h v), by
          rw [transformLin_apply, Tensor.transform_pure, boxMask_pure, insert_initial hlt,
            show f 1 + c₁ + 1 = f 1 + (c₁ + 1) by omega]
          simp only [Z] at hv ⊢
          rw [hv]⟩)
    rw [insert_initial hlt, show f 1 + c₁ + 1 = f 1 + (c₁ + 1) by omega] at key
    exact key
  have hstep₂ : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ < S.size 1 → c₂ + 1 < S.size 2 →
      U c₀ c₁ c₂ + S.len 2 (c₂ + 1) * S.table 2 c₀ c₁ ≤ U c₀ c₁ (c₂ + 1) := by
    intro c₀ c₁ c₂ h₀ h₁ h₂
    rw [hsize] at h₀ h₁ h₂
    rw [hlen 2 c₂ h₂, one_mul]
    have htab : S.table 2 c₀ c₁ ≤ T 0 1 c₀ c₁ := by
      have := htable 0 1 (by decide) (S.base 2) (fun a ha b hb => by
        show S.pair (otherFst 2) (otherSnd 2) (S.node (otherFst 2) a) (S.node (otherSnd 2) b) = _
        rw [show otherFst 2 = 0 from rfl, show otherSnd 2 = 1 from rfl, hnode 0 a ha,
          hnode 1 b hb]
        rfl) c₀ h₀ c₁ h₁
      simp only [StripSystem.table, otherFst, otherSnd, hsize]
      exact this
    refine (Nat.add_le_add_left htab _).trans ?_
    have hc₂ : c₂ < (L 2).rank := by
      have := hget 2
      simp only [Fin.val_two] at this
      omega
    obtain ⟨v, hv⟩ := exists_mask_stackRows_eq_single (Φ 2) (G 2) (L 2) (hrank 2) (hΦL 2) (hΓ 2)
      hc₂
    have hlt : f 2 + c₂ < f 2 + explicitShape.n 2 := by
      have := hrank 2
      omega
    have key := finrank_map_boxMask_add_le₂ W' (z 0) (z 1)
      (initial (f 0 + explicitShape.n 0) (f 0 + c₀)) (initial (f 1 + explicitShape.n 1) (f 1 + c₁))
      (notMem_initial hlt) (fun h => ⟨transformLin (Z 0) (Z 1) (Z 2)
        (Tensor.pure (x 0 h) (x 1 h) (L 2 *ᵥ v)),
        Submodule.mem_map_of_mem (pure_mulVec_mem_frozenSpan₂ x y L h v), by
          rw [transformLin_apply, Tensor.transform_pure, boxMask_pure, insert_initial hlt,
            show f 2 + c₂ + 1 = f 2 + (c₂ + 1) by omega]
          simp only [Z] at hv ⊢
          rw [hv]⟩)
    rw [insert_initial hlt, show f 2 + c₂ + 1 = f 2 + (c₂ + 1) by omega] at key
    exact key
  have hval := S.value_le_of U (by rw [hsize]; omega) (by rw [hsize]; omega)
    (by rw [hsize]; omega) hseed hstep₀ hstep₁ hstep₂
  rw [hsize, hsize, hsize, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel] at hval
  refine hval.trans ?_
  calc U (p.get 0) (p.get 1) (p.get 2) ≤ finrank Explicit.GenericField W' :=
        Submodule.finrank_map_le _ _
    _ ≤ finrank Explicit.GenericField W := Submodule.finrank_map_le _ _
    _ = _ := (rank_frozenFull_eq x y L).symm

end OpenTanuki.Additivity.ExplicitPair.StripBound
