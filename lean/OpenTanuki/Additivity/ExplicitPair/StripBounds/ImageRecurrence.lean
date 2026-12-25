import OpenTanuki.Additivity.ExplicitPair.StripBounds.ImagePair
import OpenTanuki.Additivity.ExplicitPair.StripBounds.Bridge
import OpenTanuki.Additivity.ExplicitPair.StripBounds.Seeds
import OpenTanuki.Additivity.ExplicitPair.StripBounds.SplitImageCheck
import OpenTanuki.Additivity.ExplicitPair.StripBounds.ImageSpan
import OpenTanuki.Tensor.FullFrozenDerivative

/-!
# Strip bounds: the recurrence of restored images bounds the frozen derivative

Fix a side `s` and maps `L_i` over the algebraic closure `F` of `ℚ(z)`, of ranks `p_i` and
coranks `f_i = n_i - p_i`, where `n = (12, 12, 13)`. Write `x_{ih}` for the generic core factors
of side `s` and `y_{ih}` for those of the opposite side. Let `W` be the span of the columns of
the frozen derivative of the modified core in the directions of all factors
(`Tensor/FullFrozenDerivative.lean`). This module proves that a recurrence of restored images
whose pair bounds are at most the split bounds of `StripBounds/SplitImageCheck.lean`, started
from a seed at most `1851 + ∏ f_i - ∏ n_i`, has value at most `dim W`
(`value_le_rank_frozenFull`, `value_splitImageSystem_le_rank_frozenFull`).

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
coordinates. The tensors `e ⊗ x_{1h} ⊗ x_{2h}` lie in `W`, and so do the tensors
`e ⊗ (L_1 y_{1h} ⊗ x_{2h} + x_{1h} ⊗ L_2 y_{2h})`, differences of columns of the coordinates of
`x_{0h}` and of `y_{0h}`. On the box of `c + e_0` they project to `e_{f_0 + c_0}` times the
matrices `Z_1 A Z_2ᵀ` restricted to the box, for the pair products and shifted sums `A` of
`imageFamily`. So the step from `c` to `c + e_0` gains at least the dimension of their span, and
similarly in the two other modes.

**Tables.** Choose `Γ` generic over `ℚ` (`exists_relative_flags_span`). Then the gains are
nondecreasing and concave in the numbers of restored directions, so the closed tables of the
recurrence stay below them as soon as the base pair bounds do. The ordinary bound is at most the
pair rank of the retained coordinates (`ordinary_le_pairRank_stackRows`), which is at most the
gain, and the split bound is at most the gain by `splitImageTerm_le_finrank`.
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

/-- The first `a ≤ p` rows of `G` times `A` have rank `a` if the first `p` rows do. -/
theorem le_rank_submatrix_mul {n p a m : ℕ} (G : Matrix (Fin n) (Fin n) L)
    (A : Matrix (Fin n) (Fin m) L) (hp : p ≤ n) (ha : a ≤ p)
    (hG : p ≤ (G.submatrix (Fin.castLE hp) id * A).rank) :
    a ≤ (G.submatrix (Fin.castLE (ha.trans hp)) id * A).rank := by
  have hli := linearIndependent_row_of_le_rank _ hG
  have : (G.submatrix (Fin.castLE (ha.trans hp)) id * A).row =
      (G.submatrix (Fin.castLE hp) id * A).row ∘ Fin.castLE ha := by
    funext t c
    rfl
  have hli' : LinearIndependent L (G.submatrix (Fin.castLE (ha.trans hp)) id * A).row := by
    rw [this]
    exact hli.comp _ (Fin.castLE_injective ha)
  rw [hli'.rank_matrix, Fintype.card_fin]

/-! ## The gains of the steps -/

section Family

variable {F : Type*} [Field F] {n : Fin 3 → ℕ} {q : ℕ}

/-- The matrices whose span gives the gain of a step of the recurrence of restored images for the
modes `j` and `k`: the pair products `x_{jh} x_{kh}ᵀ` and the shifted sums
`(L_j y_{jh}) x_{kh}ᵀ + x_{jh} (L_k y_{kh})ᵀ`. -/
def imageFamily (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (j k : Fin 3) :
    Fin q ⊕ Fin q → Matrix (Fin (n j)) (Fin (n k)) F
  | Sum.inl h => vecMulVec (x j h) (x k h)
  | Sum.inr h => vecMulVec (L j *ᵥ y j h) (x k h) + vecMulVec (x j h) (L k *ᵥ y k h)

end Family

/-- Multiplying a pair product on both sides gives the pair product of the images. -/
theorem mul_vecMulVec_mul_transpose {a b a' b' : ℕ} (Z : Matrix (Fin a') (Fin a) L)
    (Z' : Matrix (Fin b') (Fin b) L) (u : Fin a → L) (v : Fin b → L) :
    Z * vecMulVec u v * Z'ᵀ = vecMulVec (Z *ᵥ u) (Z' *ᵥ v) :=
  sandwich_vecMulVec Z Z' u v

/-- The pair rank of the retained coordinates is at most the gain: the pair products of the
masked vectors `(Φ_j x_{jh}, G_j x_{jh})` and `(Φ_k x_{kh}, G_k x_{kh})` span a subspace of the
projection of the span of `imageFamily`. -/
theorem pairRank_le_finrank_imageFamily {F : Type*} [Field F] {n : Fin 3 → ℕ} {q : ℕ}
    (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) {j k : Fin 3} {fj fk : ℕ}
    (Zj : Matrix (Fin (fj + n j)) (Fin (n j)) F) (Zk : Matrix (Fin (fk + n k)) (Fin (n k)) F)
    (I : Finset (Fin (fj + n j))) (J : Finset (Fin (fk + n k))) :
    pairRank (fun h => mask I (Zj *ᵥ x j h)) (fun h => mask J (Zk *ᵥ x k h)) ≤
      finrank F ((Submodule.span F (Set.range fun t =>
        Zj * imageFamily x y L j k t * Zkᵀ)).map (boxProj I J)) := by
  refine Submodule.finrank_mono ?_
  rw [pairSpan, Submodule.span_le]
  rintro _ ⟨h, rfl⟩
  refine ⟨Zj * imageFamily x y L j k (Sum.inl h) * Zkᵀ, Submodule.subset_span ⟨_, rfl⟩, ?_⟩
  simp only [imageFamily, mul_vecMulVec_mul_transpose, boxProj_vecMulVec]

/-- The split bound is at most the gain. Let `L_i` be maps over the algebraic closure `F` of
`ℚ(z)` of ranks `p_i`, let `Φ_i` be `f_i × n_i` matrices of full row rank with `Φ_i L_i = 0`, and
let `G_i` be `n_i × n_i` matrices whose first `p_i` rows times `L_i` have rank `p_i`. Let `j ≠ k`
be two modes, `a ≤ p_j` and `b ≤ p_k`. Then the ordinary test with output widths `f_j` and `f_k`
plus the larger of the ordinary tests with output widths `(a, f_k)` and `(b, f_j)` is at most the
dimension of the projection of the span of `Z_j A Z_kᵀ`, for the matrices `A` of `imageFamily`,
to the first `f_j + a` rows and the first `f_k + b` columns.

Indeed, the projection to the first `f_j` rows and `f_k` columns maps the span onto the pair span
of the `Φ_j x_{jh}` and `Φ_k x_{kh}`, and its kernel contains the shifted sums. Their blocks of
rows `f_j, …, f_j + a - 1` and of columns `f_k, …, f_k + b - 1` are the pair products of the
`G_j L_j y_{jh}` with the `Φ_k x_{kh}` and of the `Φ_j x_{jh}` with the `G_k L_k y_{kh}`, whose
factors are independent. -/
theorem splitImageTerm_le_finrank (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    {f : Fin 3 → ℕ} (Φ : (i : Fin 3) → Matrix (Fin (f i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    (G : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    (hΦ : ∀ i, f i ≤ (Φ i).rank) (hΦL : ∀ i, Φ i * L i = 0)
    (hG : ∀ i, (L i).rank ≤ (((G i).submatrix (Fin.castLE (L i).rank_le_height) id :
      Matrix (Fin (L i).rank) (Fin (explicitShape.n i)) Explicit.GenericField) * L i).rank)
    {j k : Fin 3} (hjk : j ≠ k) {a b : ℕ} (ha : a ≤ (L j).rank) (hb : b ≤ (L k).rank) :
    ordinary 53 (explicitShape.n j) (explicitShape.n k) (f j) (f k)
        (f j * (explicitShape.n j - f j) + f k * (explicitShape.n k - f k)) +
      max (ordinary 53 (explicitShape.n j) (explicitShape.n k) a (f k)
          (a * (explicitShape.n j - a) + f k * (explicitShape.n k - f k)))
        (ordinary 53 (explicitShape.n k) (explicitShape.n j) b (f j)
          (b * (explicitShape.n k - b) + f j * (explicitShape.n j - f j))) ≤
      finrank Explicit.GenericField ((Submodule.span Explicit.GenericField (Set.range fun t =>
        stackRows (Φ j) (G j) * imageFamily (Explicit.genericParams.x s)
          (Explicit.genericParams.x (opp s)) L j k t * (stackRows (Φ k) (G k))ᵀ)).map
        (boxProj (initial (f j + explicitShape.n j) (f j + a))
          (initial (f k + explicitShape.n k) (f k + b)))) := by
  classical
  set x := Explicit.genericParams.x s with hx
  set y := Explicit.genericParams.x (opp s) with hy
  set I := initial (f j + explicitShape.n j) (f j + a)
  set J := initial (f k + explicitShape.n k) (f k + b)
  set gen : Fin explicitShape.q ⊕ Fin explicitShape.q →
      Matrix (Fin (f j + explicitShape.n j)) (Fin (f k + explicitShape.n k))
        Explicit.GenericField := fun t =>
    stackRows (Φ j) (G j) * imageFamily x y L j k t * (stackRows (Φ k) (G k))ᵀ
  set Sb := (Submodule.span Explicit.GenericField (Set.range gen)).map (boxProj I J)
  have ha' : a ≤ explicitShape.n j := ha.trans (L j).rank_le_height
  have hb' : b ≤ explicitShape.n k := hb.trans (L k).rank_le_height
  have hgen : ∀ t, boxProj I J (gen t) ∈ Sb := fun t =>
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨t, rfl⟩)
  have hkill : ∀ i (w : Fin (explicitShape.n i) → Explicit.GenericField),
      Φ i *ᵥ (L i *ᵥ w) = 0 := fun i w => by
    rw [Matrix.mulVec_mulVec, hΦL, Matrix.zero_mulVec]
  -- Entries of the projected generators.
  have hcast : ∀ {m N : ℕ} (A : Matrix (Fin m) (Fin N) Explicit.GenericField)
      (B : Matrix (Fin N) (Fin N) Explicit.GenericField) (w : Fin N → Explicit.GenericField)
      (r : Fin m), (stackRows A B *ᵥ w) (Fin.castAdd N r) = (A *ᵥ w) r := by
    intro m N A B w r
    rw [stackRows_mulVec, Fin.append_left]
  have hnat : ∀ {m N : ℕ} (A : Matrix (Fin m) (Fin N) Explicit.GenericField)
      (B : Matrix (Fin N) (Fin N) Explicit.GenericField) (w : Fin N → Explicit.GenericField)
      (t : Fin N), (stackRows A B *ᵥ w) (Fin.natAdd m t) = (B *ᵥ w) t := by
    intro m N A B w t
    rw [stackRows_mulVec, Fin.append_right]
  have hI : ∀ r : Fin (f j), Fin.castAdd (explicitShape.n j) r ∈ I := fun r => by
    simp [I, initial]
    omega
  have hJ : ∀ c : Fin (f k), Fin.castAdd (explicitShape.n k) c ∈ J := fun c => by
    simp [J, initial]
    omega
  have hIa : ∀ t : Fin a, Fin.natAdd (f j) (Fin.castLE ha' t) ∈ I := fun t => by
    simp [I, initial]
  have hJb : ∀ t : Fin b, Fin.natAdd (f k) (Fin.castLE hb' t) ∈ J := fun t => by
    simp [J, initial]
  -- The three projections.
  let corner : Matrix (Fin (f j + explicitShape.n j)) (Fin (f k + explicitShape.n k))
      Explicit.GenericField →ₗ[Explicit.GenericField]
        Matrix (Fin (f j)) (Fin (f k)) Explicit.GenericField :=
    { toFun := fun M => M.submatrix (Fin.castAdd _) (Fin.castAdd _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let blockA : Matrix (Fin (f j + explicitShape.n j)) (Fin (f k + explicitShape.n k))
      Explicit.GenericField →ₗ[Explicit.GenericField]
        Matrix (Fin a) (Fin (f k)) Explicit.GenericField :=
    { toFun := fun M => M.submatrix (fun t => Fin.natAdd (f j) (Fin.castLE ha' t))
        (Fin.castAdd _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let blockB : Matrix (Fin (f j + explicitShape.n j)) (Fin (f k + explicitShape.n k))
      Explicit.GenericField →ₗ[Explicit.GenericField]
        Matrix (Fin (f j)) (Fin b) Explicit.GenericField :=
    { toFun := fun M => M.submatrix (Fin.castAdd _)
        (fun t => Fin.natAdd (f k) (Fin.castLE hb' t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  set Pξ : Matrix (Fin a) (Fin (explicitShape.n j)) Explicit.GenericField :=
    (G j).submatrix (Fin.castLE ha') id * L j
  set Pη : Matrix (Fin b) (Fin (explicitShape.n k)) Explicit.GenericField :=
    (G k).submatrix (Fin.castLE hb') id * L k
  have hPξ : ∀ w t, (Pξ *ᵥ w) t = (G j *ᵥ (L j *ᵥ w)) (Fin.castLE ha' t) := by
    intro w t
    simp only [Pξ, ← Matrix.mulVec_mulVec]
    rfl
  have hPη : ∀ w t, (Pη *ᵥ w) t = (G k *ᵥ (L k *ᵥ w)) (Fin.castLE hb' t) := by
    intro w t
    simp only [Pη, ← Matrix.mulVec_mulVec]
    rfl
  have hc1 : ∀ h, corner (boxProj I J (gen (Sum.inl h))) =
      vecMulVec (Φ j *ᵥ x j h) (Φ k *ᵥ x k h) := by
    intro h
    show (boxProj I J (gen (Sum.inl h))).submatrix (Fin.castAdd _) (Fin.castAdd _) = _
    ext r c
    simp only [Matrix.submatrix_apply, boxProj_apply, hI r, hJ c, ite_true, gen, imageFamily,
      mul_vecMulVec_mul_transpose, vecMulVec_apply, hcast]
  have hc2 : ∀ h, corner (boxProj I J (gen (Sum.inr h))) = 0 := by
    intro h
    show (boxProj I J (gen (Sum.inr h))).submatrix (Fin.castAdd _) (Fin.castAdd _) = _
    ext r c
    simp only [Matrix.submatrix_apply, boxProj_apply,
      hI r, hJ c, ite_true, gen, imageFamily, Matrix.mul_add, Matrix.add_mul,
      mul_vecMulVec_mul_transpose, Matrix.add_apply, vecMulVec_apply, hcast, hkill,
      Pi.zero_apply, zero_mul, mul_zero, add_zero, Matrix.zero_apply]
  have hA : ∀ h, blockA (boxProj I J (gen (Sum.inr h))) =
      vecMulVec (Pξ *ᵥ y j h) (Φ k *ᵥ x k h) := by
    intro h
    show (boxProj I J (gen (Sum.inr h))).submatrix (fun t => Fin.natAdd (f j) (Fin.castLE ha' t))
      (Fin.castAdd _) = _
    ext t c
    simp only [Matrix.submatrix_apply, boxProj_apply,
      hIa t, hJ c, ite_true, gen, imageFamily, Matrix.mul_add, Matrix.add_mul,
      mul_vecMulVec_mul_transpose, Matrix.add_apply, vecMulVec_apply, hcast, hnat, hkill,
      Pi.zero_apply, mul_zero, add_zero, hPξ]
  have hB : ∀ h, blockB (boxProj I J (gen (Sum.inr h))) =
      vecMulVec (Φ j *ᵥ x j h) (Pη *ᵥ y k h) := by
    intro h
    show (boxProj I J (gen (Sum.inr h))).submatrix (Fin.castAdd _)
      (fun t => Fin.natAdd (f k) (Fin.castLE hb' t)) = _
    ext r t
    simp only [Matrix.submatrix_apply, boxProj_apply,
      hI r, hJb t, ite_true, gen, imageFamily, Matrix.mul_add, Matrix.add_mul,
      mul_vecMulVec_mul_transpose, Matrix.add_apply, vecMulVec_apply, hcast, hnat, hkill,
      Pi.zero_apply, zero_mul, zero_add, hPη]
  -- The dimension count.
  set N := Submodule.span Explicit.GenericField
    (Set.range fun h : Fin explicitShape.q => boxProj I J (gen (Sum.inr h)))
  have hN : N ≤ Sb ⊓ LinearMap.ker corner := by
    rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    exact ⟨hgen _, hc2 h⟩
  have hsplit := finrank_map_add_finrank_inf_ker corner Sb
  have h1 : pairRank (fun h => Φ j *ᵥ x j h) (fun h => Φ k *ᵥ x k h) ≤
      finrank Explicit.GenericField (Sb.map corner) := by
    refine Submodule.finrank_mono ?_
    rw [pairSpan, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    exact ⟨_, hgen (Sum.inl h), hc1 h⟩
  have h2 := Submodule.finrank_mono hN
  have h3 : pairRank (fun h => Pξ *ᵥ y j h) (fun h => Φ k *ᵥ x k h) ≤
      finrank Explicit.GenericField N := by
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le blockA N)
    rw [pairSpan, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨h, rfl⟩, hA h⟩
  have h4 : pairRank (fun h => Pη *ᵥ y k h) (fun h => Φ j *ᵥ x j h) ≤
      finrank Explicit.GenericField N := by
    rw [pairRank_comm]
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le blockB N)
    rw [pairSpan, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨h, rfl⟩, hB h⟩
  -- The ordinary bounds.
  have hs : opp s ≠ s := by fin_cases s <;> decide
  have o1 := ordinary_le_pairRank_factors (s := s) (s' := s) (i := j) (j := k)
    (fun e => hjk (congrArg Prod.snd e)) (Φ j) (Φ k) (hΦ j) (hΦ k)
  have o2 := ordinary_le_pairRank_factors (s := opp s) (s' := s) (i := j) (j := k)
    (fun e => hs (congrArg Prod.fst e)) Pξ (Φ k)
    (le_rank_submatrix_mul (G j) (L j) (L j).rank_le_height ha (hG j)) (hΦ k)
  have o3 := ordinary_le_pairRank_factors (s := opp s) (s' := s) (i := k) (j := j)
    (fun e => hs (congrArg Prod.fst e)) Pη (Φ j)
    (le_rank_submatrix_mul (G k) (L k) (L k).rank_le_height hb (hG k)) (hΦ j)
  rw [← hx] at o1 o2 o3
  rw [← hy] at o2 o3
  have hmax := max_le (o2.trans h3) (o3.trans h4)
  calc _ ≤ pairRank (fun h => Φ j *ᵥ x j h) (fun h => Φ k *ᵥ x k h) +
        finrank Explicit.GenericField N := add_le_add o1 hmax
    _ ≤ finrank Explicit.GenericField (Sb.map corner) +
        finrank Explicit.GenericField ↥(Sb ⊓ LinearMap.ker corner) := add_le_add h1 h2
    _ = _ := hsplit

/-! ## The recurrence of restored images -/

/-- A pure tensor with a unit vector in mode `0` has a single nonzero slice. -/
theorem pure_single_left {N₀ N₁ N₂ : ℕ} (x : Fin N₀) (a : Fin N₁ → L) (b : Fin N₂ → L) :
    Tensor.pure (Pi.single x 1) a b = fun i j o => if i = x then vecMulVec a b j o else 0 := by
  funext i j o
  by_cases hi : i = x
  · subst hi
    simp [Tensor.pure, vecMulVec_apply]
  · simp [Tensor.pure, hi]

/-- A pure tensor with a unit vector in mode `1` has a single nonzero slice. -/
theorem pure_single_mid {N₀ N₁ N₂ : ℕ} (x : Fin N₁) (a : Fin N₀ → L) (b : Fin N₂ → L) :
    Tensor.pure a (Pi.single x 1) b = fun i j o => if j = x then vecMulVec a b i o else 0 := by
  funext i j o
  by_cases hj : j = x
  · subst hj
    simp [Tensor.pure, vecMulVec_apply]
  · simp [Tensor.pure, hj]

/-- A pure tensor with a unit vector in mode `2` has a single nonzero slice. -/
theorem pure_single_right {N₀ N₁ N₂ : ℕ} (x : Fin N₂) (a : Fin N₀ → L) (b : Fin N₁ → L) :
    Tensor.pure a b (Pi.single x 1) = fun i j o => if o = x then vecMulVec a b i j else 0 := by
  funext i j o
  by_cases ho : o = x
  · subst ho
    simp [Tensor.pure, vecMulVec_apply]
  · simp [Tensor.pure, ho]

/-- The recurrence of restored images bounds the frozen derivative. Let `L_i` be maps over the
algebraic closure `F` of `ℚ(z)`, with the profile `p = (rank L_0, rank L_1, rank L_2)`. Let `S`
be a strip system whose nodes in each mode `i` are `0, 1, …, p_i`, whose pair bounds for the modes
`j < k` are at most the split bounds `splitImagePair p j k`, and whose seed is at most
`1851 + ∏ f_i - ∏ n_i` at the start and zero elsewhere. Then the value of `S` is at most the rank
of the frozen derivative of the generic modified core of side `s` in the directions of all
factors. -/
theorem value_le_rank_frozenFull (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField) (S : StripSystem)
    (hnodes : ∀ i, S.nodes i =
      List.range (Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) i + 1))
    (hpair : ∀ j k a b, j < k → k < 3 →
      a ≤ Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) j →
      b ≤ Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) k →
      S.pair j k a b ≤ splitImagePair ((L 0).rank, (L 1).rank, (L 2).rank) j k a b)
    (hseed : ∀ b₀ b₁ b₂, b₀ ≤ (L 0).rank → b₁ ≤ (L 1).rank → b₂ ≤ (L 2).rank →
      S.seed b₀ b₁ b₂ ≤ if b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 then
        tangentSeed ((L 0).rank, (L 1).rank, (L 2).rank) else 0) :
    S.value ≤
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
  obtain ⟨Γ, hΓ, hex⟩ := exists_relative_flags_span (k := ℚ)
    (fun j k => imageFamily x y L j k) Φ L (p := fun i => (L i).rank) hrank (fun i => le_rfl)
  let G : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField := fun i => (Γ i).map (algebraMap ℚ Explicit.GenericField)
  let Z : (i : Fin 3) → Matrix (Fin (f i + explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField := fun i => stackRows (Φ i) (G i)
  let W := frozenSpan x y L
  let W' := W.map (transformLin (Z 0) (Z 1) (Z 2))
  let U : ℕ → ℕ → ℕ → ℕ := fun c₀ c₁ c₂ => finrank Explicit.GenericField
    (W'.map (boxMask (initial (f 0 + explicitShape.n 0) (f 0 + c₀))
      (initial (f 1 + explicitShape.n 1) (f 1 + c₁))
      (initial (f 2 + explicitShape.n 2) (f 2 + c₂))))
  let gF : (j k : Fin 3) → ℕ → ℕ → ℕ := fun j k a b =>
    finrank Explicit.GenericField ((Submodule.span Explicit.GenericField (Set.range fun t =>
      Z j * imageFamily x y L j k t * (Z k)ᵀ)).map
        (boxProj (initial (f j + explicitShape.n j) (f j + a))
          (initial (f k + explicitShape.n k) (f k + b))))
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
  -- The split pair bounds are at most the gains.
  have hle : ∀ j k : Fin 3, j ≠ k → ∀ a b, a ≤ (L j).rank → b ≤ (L k).rank →
      splitImagePair p j.val k.val a b ≤ gF j k a b := by
    intro j k hjk a b ha hb
    refine max_le ?_ ?_
    · have hRj := le_rank_stackRows_submatrix (Φ j) (G j) (L j) (hrank j) ha (hΦrank j) (hΦL j)
        (hΓ j)
      have hRk := le_rank_stackRows_submatrix (Φ k) (G k) (L k) (hrank k) hb (hΦrank k) (hΦL k)
        (hΓ k)
      have key := ordinary_le_pairRank_stackRows s hjk (Φ j) (Φ k) (Γ j) (Γ k)
        (ha.trans (hrank j)) (hb.trans (hrank k)) hRj hRk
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
      exact key.trans (pairRank_le_finrank_imageFamily x y L (Z j) (Z k) _ _)
    · have e1 : splitImageTerm p j.val k.val a b =
          ordinary 53 (explicitShape.n j) (explicitShape.n k) (f j) (f k)
              (f j * (explicitShape.n j - f j) + f k * (explicitShape.n k - f k)) +
            max (ordinary 53 (explicitShape.n j) (explicitShape.n k) a (f k)
                (a * (explicitShape.n j - a) + f k * (explicitShape.n k - f k)))
              (ordinary 53 (explicitShape.n k) (explicitShape.n j) b (f j)
                (b * (explicitShape.n k - b) + f j * (explicitShape.n j - f j))) := by
        unfold splitImageTerm
        rw [hwidth, hwidth, hcorank, hcorank]
        rfl
      rw [e1]
      exact splitImageTerm_le_finrank s L Φ G hΦrank hΦL hΓ hjk ha hb
  -- The closed tables stay below the gains.
  have htable : ∀ j k : Fin 3, j ≠ k → ∀ t : ℕ → ℕ → ℕ,
      (∀ a < (L j).rank + 1, ∀ b < (L k).rank + 1, t a b ≤ splitImagePair p j.val k.val a b) →
      ∀ a < (L j).rank + 1, ∀ b < (L k).rank + 1,
        closeTable ((L j).rank + 1) ((L k).rank + 1) t a b ≤ gF j k a b := by
    intro j k hjk t ht
    refine closeTable_le_finrank_boxProj _ (hrank j) (hrank k) (fun I J => hex j k hjk I J) t ?_
    intro a ha b hb
    exact (ht a ha b hb).trans (hle j k hjk a b (Nat.lt_succ_iff.mp ha) (Nat.lt_succ_iff.mp hb))
  -- The seeds.
  have hseed' : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ < S.size 1 → c₂ < S.size 2 →
      S.seed (S.node 0 c₀) (S.node 1 c₁) (S.node 2 c₂) ≤ U c₀ c₁ c₂ := by
    intro c₀ c₁ c₂ h₀ h₁ h₂
    rw [hsize] at h₀ h₁ h₂
    rw [hnode 0 c₀ h₀, hnode 1 c₁ h₁, hnode 2 c₂ h₂]
    refine (hseed c₀ c₁ c₂ (Nat.lt_succ_iff.mp h₀) (Nat.lt_succ_iff.mp h₁)
      (Nat.lt_succ_iff.mp h₂)).trans ?_
    split_ifs with hc
    · obtain ⟨rfl, rfl, rfl⟩ := hc
      have key := tangentSeed_le_finrank_map_boxMask s L Φ G hΦrank hΦL
      have e : tangentSeed p = 1851 + f 0 * f 1 * f 2 - 12 * 12 * 13 := rfl
      rw [e]
      simpa only [U, W', W, Z, Nat.add_zero] using key
    · exact Nat.zero_le _
  -- The steps.
  have hgF : ∀ j k a b, gF j k a b = finrank Explicit.GenericField
      (Submodule.span Explicit.GenericField (Set.range fun t =>
        boxProj (initial (f j + explicitShape.n j) (f j + a))
          (initial (f k + explicitShape.n k) (f k + b))
          (Z j * imageFamily x y L j k t * (Z k)ᵀ))) := by
    intro j k a b
    show finrank Explicit.GenericField ((Submodule.span Explicit.GenericField (Set.range fun t =>
      Z j * imageFamily x y L j k t * (Z k)ᵀ)).map
        (boxProj (initial (f j + explicitShape.n j) (f j + a))
          (initial (f k + explicitShape.n k) (f k + b)))) = _
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hkillZ : ∀ i (v : Fin (explicitShape.n i) → Explicit.GenericField),
      Φ i *ᵥ (L i *ᵥ v) = 0 := fun i v => by
    rw [Matrix.mulVec_mulVec, hΦL, Matrix.zero_mulVec]
  have hstep₀ : ∀ c₀ c₁ c₂, c₀ + 1 < S.size 0 → c₁ < S.size 1 → c₂ < S.size 2 →
      U c₀ c₁ c₂ + S.len 0 (c₀ + 1) * S.table 0 c₁ c₂ ≤ U (c₀ + 1) c₁ c₂ := by
    intro c₀ c₁ c₂ h₀ h₁ h₂
    rw [hsize] at h₀ h₁ h₂
    rw [hlen 0 c₀ h₀, one_mul]
    have htab : S.table 0 c₁ c₂ ≤ gF 1 2 c₁ c₂ := by
      have := htable 1 2 (by decide) (S.base 0) (fun a ha b hb => by
        show S.pair (otherFst 0) (otherSnd 0) (S.node (otherFst 0) a) (S.node (otherSnd 0) b) ≤ _
        rw [show otherFst 0 = 1 from rfl, show otherSnd 0 = 2 from rfl, hnode 1 a ha,
          hnode 2 b hb]
        exact hpair 1 2 a b (by decide) (by decide) (Nat.lt_succ_iff.mp ha)
          (Nat.lt_succ_iff.mp hb)) c₁ h₁ c₂ h₂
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
    have hv' : mask (insert ⟨f 0 + c₀, hlt⟩ (initial (f 0 + explicitShape.n 0) (f 0 + c₀)))
        (Z 0 *ᵥ (L 0 *ᵥ v)) = Pi.single ⟨f 0 + c₀, hlt⟩ 1 := by
      rw [insert_initial hlt, show f 0 + c₀ + 1 = f 0 + (c₀ + 1) by omega]
      exact hv
    have key := finrank_map_boxMask_add_le_span₀ W'
      (fun t => boxProj (initial (f 1 + explicitShape.n 1) (f 1 + c₁))
        (initial (f 2 + explicitShape.n 2) (f 2 + c₂)) (Z 1 * imageFamily x y L 1 2 t * (Z 2)ᵀ))
      (initial (f 1 + explicitShape.n 1) (f 1 + c₁)) (initial (f 2 + explicitShape.n 2) (f 2 + c₂))
      (notMem_initial hlt) (fun t => by
        rcases t with h | h
        · refine ⟨transformLin (Z 0) (Z 1) (Z 2) (Tensor.pure (L 0 *ᵥ v) (x 1 h) (x 2 h)),
            Submodule.mem_map_of_mem (pure_mulVec_mem_frozenSpan₀ x y L h v), ?_⟩
          rw [transformLin_apply, Tensor.transform_pure, boxMask_pure, hv', pure_single_left]
          simp only [imageFamily, mul_vecMulVec_mul_transpose, boxProj_vecMulVec]
        · refine ⟨transformLin (Z 0) (Z 1) (Z 2)
            (Tensor.pure (L 0 *ᵥ v) (L 1 *ᵥ y 1 h) (x 2 h) +
              Tensor.pure (L 0 *ᵥ v) (x 1 h) (L 2 *ᵥ y 2 h)), Submodule.mem_map_of_mem ?_, ?_⟩
          · have h1 := pure_add_mem_frozenSpan₀ x y L h (L 0 *ᵥ v)
            have h2 := pure_mulVec_mem_frozenSpan₀ x y L h v
            have := sub_mem h1 h2
            rwa [add_assoc, add_sub_cancel_left] at this
          · rw [map_add, transformLin_apply, transformLin_apply, Tensor.transform_pure,
              Tensor.transform_pure, map_add, boxMask_pure, boxMask_pure, hv', pure_single_left,
              pure_single_left]
            funext i j o
            simp only [imageFamily, Matrix.mul_add, Matrix.add_mul, map_add,
              mul_vecMulVec_mul_transpose, boxProj_vecMulVec, Pi.add_apply, Matrix.add_apply]
            split_ifs <;> simp)
    rw [insert_initial hlt, show f 0 + c₀ + 1 = f 0 + (c₀ + 1) by omega, ← hgF] at key
    exact key
  have hstep₁ : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ + 1 < S.size 1 → c₂ < S.size 2 →
      U c₀ c₁ c₂ + S.len 1 (c₁ + 1) * S.table 1 c₀ c₂ ≤ U c₀ (c₁ + 1) c₂ := by
    intro c₀ c₁ c₂ h₀ h₁ h₂
    rw [hsize] at h₀ h₁ h₂
    rw [hlen 1 c₁ h₁, one_mul]
    have htab : S.table 1 c₀ c₂ ≤ gF 0 2 c₀ c₂ := by
      have := htable 0 2 (by decide) (S.base 1) (fun a ha b hb => by
        show S.pair (otherFst 1) (otherSnd 1) (S.node (otherFst 1) a) (S.node (otherSnd 1) b) ≤ _
        rw [show otherFst 1 = 0 from rfl, show otherSnd 1 = 2 from rfl, hnode 0 a ha,
          hnode 2 b hb]
        exact hpair 0 2 a b (by decide) (by decide) (Nat.lt_succ_iff.mp ha)
          (Nat.lt_succ_iff.mp hb)) c₀ h₀ c₂ h₂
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
    have hv' : mask (insert ⟨f 1 + c₁, hlt⟩ (initial (f 1 + explicitShape.n 1) (f 1 + c₁)))
        (Z 1 *ᵥ (L 1 *ᵥ v)) = Pi.single ⟨f 1 + c₁, hlt⟩ 1 := by
      rw [insert_initial hlt, show f 1 + c₁ + 1 = f 1 + (c₁ + 1) by omega]
      exact hv
    have key := finrank_map_boxMask_add_le_span₁ W'
      (fun t => boxProj (initial (f 0 + explicitShape.n 0) (f 0 + c₀))
        (initial (f 2 + explicitShape.n 2) (f 2 + c₂)) (Z 0 * imageFamily x y L 0 2 t * (Z 2)ᵀ))
      (initial (f 0 + explicitShape.n 0) (f 0 + c₀)) (initial (f 2 + explicitShape.n 2) (f 2 + c₂))
      (notMem_initial hlt) (fun t => by
        rcases t with h | h
        · refine ⟨transformLin (Z 0) (Z 1) (Z 2) (Tensor.pure (x 0 h) (L 1 *ᵥ v) (x 2 h)),
            Submodule.mem_map_of_mem (pure_mulVec_mem_frozenSpan₁ x y L h v), ?_⟩
          rw [transformLin_apply, Tensor.transform_pure, boxMask_pure, hv', pure_single_mid]
          simp only [imageFamily, mul_vecMulVec_mul_transpose, boxProj_vecMulVec]
        · refine ⟨transformLin (Z 0) (Z 1) (Z 2)
            (Tensor.pure (L 0 *ᵥ y 0 h) (L 1 *ᵥ v) (x 2 h) +
              Tensor.pure (x 0 h) (L 1 *ᵥ v) (L 2 *ᵥ y 2 h)), Submodule.mem_map_of_mem ?_, ?_⟩
          · have h1 := pure_add_mem_frozenSpan₁ x y L h (L 1 *ᵥ v)
            have h2 := pure_mulVec_mem_frozenSpan₁ x y L h v
            have := sub_mem h1 h2
            rwa [add_assoc, add_sub_cancel_left] at this
          · rw [map_add, transformLin_apply, transformLin_apply, Tensor.transform_pure,
              Tensor.transform_pure, map_add, boxMask_pure, boxMask_pure, hv', pure_single_mid,
              pure_single_mid]
            funext i j o
            simp only [imageFamily, Matrix.mul_add, Matrix.add_mul, map_add,
              mul_vecMulVec_mul_transpose, boxProj_vecMulVec, Pi.add_apply, Matrix.add_apply]
            split_ifs <;> simp)
    rw [insert_initial hlt, show f 1 + c₁ + 1 = f 1 + (c₁ + 1) by omega, ← hgF] at key
    exact key
  have hstep₂ : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ < S.size 1 → c₂ + 1 < S.size 2 →
      U c₀ c₁ c₂ + S.len 2 (c₂ + 1) * S.table 2 c₀ c₁ ≤ U c₀ c₁ (c₂ + 1) := by
    intro c₀ c₁ c₂ h₀ h₁ h₂
    rw [hsize] at h₀ h₁ h₂
    rw [hlen 2 c₂ h₂, one_mul]
    have htab : S.table 2 c₀ c₁ ≤ gF 0 1 c₀ c₁ := by
      have := htable 0 1 (by decide) (S.base 2) (fun a ha b hb => by
        show S.pair (otherFst 2) (otherSnd 2) (S.node (otherFst 2) a) (S.node (otherSnd 2) b) ≤ _
        rw [show otherFst 2 = 0 from rfl, show otherSnd 2 = 1 from rfl, hnode 0 a ha,
          hnode 1 b hb]
        exact hpair 0 1 a b (by decide) (by decide) (Nat.lt_succ_iff.mp ha)
          (Nat.lt_succ_iff.mp hb)) c₀ h₀ c₁ h₁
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
    have hv' : mask (insert ⟨f 2 + c₂, hlt⟩ (initial (f 2 + explicitShape.n 2) (f 2 + c₂)))
        (Z 2 *ᵥ (L 2 *ᵥ v)) = Pi.single ⟨f 2 + c₂, hlt⟩ 1 := by
      rw [insert_initial hlt, show f 2 + c₂ + 1 = f 2 + (c₂ + 1) by omega]
      exact hv
    have key := finrank_map_boxMask_add_le_span₂ W'
      (fun t => boxProj (initial (f 0 + explicitShape.n 0) (f 0 + c₀))
        (initial (f 1 + explicitShape.n 1) (f 1 + c₁)) (Z 0 * imageFamily x y L 0 1 t * (Z 1)ᵀ))
      (initial (f 0 + explicitShape.n 0) (f 0 + c₀)) (initial (f 1 + explicitShape.n 1) (f 1 + c₁))
      (notMem_initial hlt) (fun t => by
        rcases t with h | h
        · refine ⟨transformLin (Z 0) (Z 1) (Z 2) (Tensor.pure (x 0 h) (x 1 h) (L 2 *ᵥ v)),
            Submodule.mem_map_of_mem (pure_mulVec_mem_frozenSpan₂ x y L h v), ?_⟩
          rw [transformLin_apply, Tensor.transform_pure, boxMask_pure, hv', pure_single_right]
          simp only [imageFamily, mul_vecMulVec_mul_transpose, boxProj_vecMulVec]
        · refine ⟨transformLin (Z 0) (Z 1) (Z 2)
            (Tensor.pure (L 0 *ᵥ y 0 h) (x 1 h) (L 2 *ᵥ v) +
              Tensor.pure (x 0 h) (L 1 *ᵥ y 1 h) (L 2 *ᵥ v)), Submodule.mem_map_of_mem ?_, ?_⟩
          · have h1 := pure_add_mem_frozenSpan₂ x y L h (L 2 *ᵥ v)
            have h2 := pure_mulVec_mem_frozenSpan₂ x y L h v
            have := sub_mem h1 h2
            rwa [add_assoc, add_sub_cancel_left] at this
          · rw [map_add, transformLin_apply, transformLin_apply, Tensor.transform_pure,
              Tensor.transform_pure, map_add, boxMask_pure, boxMask_pure, hv', pure_single_right,
              pure_single_right]
            funext i j o
            simp only [imageFamily, Matrix.mul_add, Matrix.add_mul, map_add,
              mul_vecMulVec_mul_transpose, boxProj_vecMulVec, Pi.add_apply, Matrix.add_apply]
            split_ifs <;> simp)
    rw [insert_initial hlt, show f 2 + c₂ + 1 = f 2 + (c₂ + 1) by omega, ← hgF] at key
    exact key
  have hval := S.value_le_of U (by rw [hsize]; omega) (by rw [hsize]; omega)
    (by rw [hsize]; omega) hseed' hstep₀ hstep₁ hstep₂
  rw [hsize, hsize, hsize, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel] at hval
  refine hval.trans ?_
  calc U (p.get 0) (p.get 1) (p.get 2) ≤ finrank Explicit.GenericField W' :=
        Submodule.finrank_map_le _ _
    _ ≤ finrank Explicit.GenericField W := Submodule.finrank_map_le _ _
    _ = _ := (rank_frozenFull_eq x y L).symm

/-- The recurrence of restored images with split pair bounds bounds the frozen derivative. For
every seed `v₀` at most `1851 + ∏ f_i - ∏ n_i`, its value is at most the rank of the frozen
derivative of the generic modified core of side `s` in the directions of all factors. -/
theorem value_splitImageSystem_le_rank_frozenFull (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    {v₀ : ℕ} (hv₀ : v₀ ≤ tangentSeed ((L 0).rank, (L 1).rank, (L 2).rank)) :
    (splitImageSystem ((L 0).rank, (L 1).rank, (L 2).rank) v₀).value ≤
      (frozenFull (Explicit.genericParams.x s) (Explicit.genericParams.x (opp s)) L).rank :=
  value_le_rank_frozenFull s L _ (fun _ => rfl) (fun _ _ _ _ _ _ _ _ => le_rfl)
    (fun b₀ b₁ b₂ _ _ _ => by
      show (if b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 then v₀ else 0) ≤ _
      split_ifs
      · exact hv₀
      · exact le_rfl)

end OpenTanuki.Additivity.ExplicitPair.StripBound
