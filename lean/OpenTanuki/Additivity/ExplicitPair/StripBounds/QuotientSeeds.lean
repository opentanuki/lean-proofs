import OpenTanuki.Additivity.ExplicitPair.StripBounds.QuotientModels

/-!
# Strip bounds: seeds of the recurrence of restored images from quotient boxes

Fix a side `s` and maps `L_i` over the algebraic closure `F` of `ℚ(z)`, of ranks `p_i` and coranks
`f_i = n_i - p_i`, where `n = (12, 12, 13)`. Write `x_{ih}` for the generic core factors of side `s`
and `y_{ih}` for those of the opposite side. Choose quotient charts of the `L_i` (`Charts`): rows
`A_i`, `B_i` over `ℚ` and a matrix `H_i` over `F` with `A_i L_i = H_i B_i L_i`, as in
`StripBounds/QuotientChart.lean`.

**Factors.** The quotient factor of mode `m` is `Ψ_m (x_{mh} + L_m y_{mh}) = Ψ_m x_{mh}`, for the
quotient map `Ψ_m = A_m - H_m B_m` (`quotientFactor`). In the coordinates `(A_m x, B_m x)`, which
are rational and independent, the first `b` coordinates of any rational change of basis of
`Ψ_m x_{mh}` are `X_h + V (B_m x_{mh})` with `X_h` rational in `x_{mh}` and `V` of size `b × p_m`
(`hasModel_quotientFactor`). The partial quotient factor of mode `i` with `k` restored directions
is `P_k (x_{ih} + L_i y_{ih})` (`partialFactor`). Its first `b` coordinates after a rational change
of basis are `X_h + U Ξ_h`, where `Ξ_h = (y_{ih}, D_i x_{ih})`, the matrix `D_i` consists of the rows
`k, …, p_i - 1` of `B_i`, and `U` has rank at most `min(b, min(f_i + k, p_i))`
(`hasModel_partialQuotient`). Indeed, the shift `P_k L_i y` only sees the first `k` coordinates of
`B_i L_i y`, and the dropped directions add a shift confined to the `f_i` free rows. If `f_i = 0`,
the source vectors are the `y_{ih}` alone (`hasModel_partialQuotient_of_eq_zero`).

**Bounds.** The coordinates of the `x_{mh}` and `y_{mh}`, over all modes and terms, are
algebraically independent (`algebraicIndependent_coreVectors`). With the models above,
`StripBounds/QuotientModels.lean` gives two families of bounds.

* The recurrence in quotient boxes without a retained mode, at the widths `f_i`, is at most the
  dimension of the tangent space at `∑_h Ψ_0 x_{0h} ⊗ Ψ_1 x_{1h} ⊗ Ψ_2 x_{2h}`
  (`bottom_none_le_finrank_cpTangent`).
* For every mode `i` and every `k ≤ p_i`, the recurrence in quotient boxes of the start of mode `i`
  with `k` restored directions (`modeStart`: caps `min(f_i + k, p_i)` in mode `i`, widths `f_i + k`
  there, source width `n_i + p_i - k`, or `n_i` if `f_i = 0`) is at most the dimension of the tangent
  space at the partial quotient factor of mode `i` and the quotient factors of the two other modes
  (`bottom_modeStart_zero_le`, `bottom_modeStart_one_le`, `bottom_modeStart_two_le`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-! ## Rows of rational matrices -/

section Rows

variable {K : Type*} [Field K]

/-- The rows of a matrix are linearly independent exactly when no nonzero row vector multiplies
it to zero. -/
theorem linearIndependent_row_iff' {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ K) :
    LinearIndependent K M.row ↔ ∀ g : ι → K, g ᵥ* M = 0 → g = 0 := by
  rw [Fintype.linearIndependent_iff]
  have hsum : ∀ g : ι → K, ∑ i, g i • M.row i = g ᵥ* M := by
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

/-- Stacking the rows of `C M₁` on those of `M₂` keeps linear independence, if the rows of `M₁` and
`M₂` together and the rows of `C` are linearly independent. -/
theorem linearIndependent_fromRows_mul {ι₁ ι₂ κ a : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [Fintype a] (M₁ : Matrix ι₁ κ K) (M₂ : Matrix ι₂ κ K)
    (hM : LinearIndependent K (fromRows M₁ M₂).row) (C : Matrix a ι₁ K)
    (hC : LinearIndependent K C.row) : LinearIndependent K (fromRows (C * M₁) M₂).row := by
  rw [linearIndependent_row_iff'] at hM hC ⊢
  intro g hg
  rw [Matrix.vecMul_fromRows, ← Matrix.vecMul_vecMul] at hg
  have h := hM (Sum.elim ((g ∘ Sum.inl) ᵥ* C) (g ∘ Sum.inr)) (by
    rw [Matrix.vecMul_fromRows]
    simpa using hg)
  have h1 : (g ∘ Sum.inl) ᵥ* C = 0 := by
    funext r
    exact congrFun h (Sum.inl r)
  have h2 : g ∘ Sum.inr = 0 := by
    funext r
    exact congrFun h (Sum.inr r)
  have h3 := hC _ h1
  funext r
  rcases r with r | r
  · exact congrFun h3 r
  · exact congrFun h2 r

/-- The first `b` rows of an invertible matrix are linearly independent. -/
theorem linearIndependent_row_submatrix_castLE {w b : ℕ} (G : Matrix (Fin w) (Fin w) K)
    (hG : G.det ≠ 0) (hb : b ≤ w) :
    LinearIndependent K (G.submatrix (Fin.castLE hb) id).row :=
  (Matrix.linearIndependent_rows_of_det_ne_zero hG).comp _ (Fin.castLE_injective hb)

/-- Rows indexed by `Fin (f + s) ⊕ Fin (p - s)` taken from rows indexed by `Fin f ⊕ Fin p`: the
first `f` rows, then the rows `0, …, s - 1`, then the rows `s, …, p - 1`. -/
def splitRows (f p s : ℕ) (hs : s ≤ p) : Fin (f + s) ⊕ Fin (p - s) → Fin f ⊕ Fin p
  | Sum.inl r => Fin.addCases (motive := fun _ => Fin f ⊕ Fin p) Sum.inl
      (fun t => Sum.inr (Fin.castLE hs t)) r
  | Sum.inr t => Sum.inr ⟨s + t, by omega⟩

theorem splitRows_injective (f p s : ℕ) (hs : s ≤ p) : Function.Injective (splitRows f p s hs) := by
  intro c c' h
  rcases c with r | t <;> rcases c' with r' | t'
  · revert h
    refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r <;>
      refine Fin.addCases (fun r₁' => ?_) (fun r₂' => ?_) r' <;>
      simp [splitRows, Fin.ext_iff]
  · revert h
    refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r <;> simp [splitRows, Fin.ext_iff]
    all_goals omega
  · revert h
    refine Fin.addCases (fun r₁' => ?_) (fun r₂' => ?_) r' <;> simp [splitRows, Fin.ext_iff]
    all_goals omega
  · simp only [splitRows, Sum.inr.injEq, Fin.mk.injEq] at h
    congr 1
    exact Fin.ext (by omega)

omit [Field K] in
/-- The first `s` rows of `B` and its rows `s, …, p - 1`. -/
theorem fromRows_stackRows_row_eq {f p n s : ℕ} (hs : s ≤ p) (A : Matrix (Fin f) (Fin n) K)
    (B : Matrix (Fin p) (Fin n) K) :
    (fromRows (stackRows A (B.submatrix (Fin.castLE hs) id))
      (B.submatrix (fun t : Fin (p - s) => (⟨s + t, by omega⟩ : Fin p)) id)).row =
      (fromRows A B).row ∘ splitRows f p s hs := by
  funext c j
  rcases c with r | t
  · refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r
    · show _ = fromRows A B (splitRows f p s hs (Sum.inl (Fin.castAdd s r₁))) j
      simp [splitRows, Matrix.row]
    · show _ = fromRows A B (splitRows f p s hs (Sum.inl (Fin.natAdd f r₂))) j
      simp [splitRows, Matrix.row]
  · show _ = fromRows A B (splitRows f p s hs (Sum.inr t)) j
    simp [splitRows, Matrix.row]

end Rows

/-! ## Models of the quotient and partial quotient factors -/

section ChartModels

variable {F : Type*} [Field F] [Algebra ℚ F]

omit [Algebra ℚ F] in
/-- Truncating `G v` keeps the first rows of `G`. -/
theorem truncate_mulVec {w b : ℕ} (hb : b ≤ w) (G : Matrix (Fin w) (Fin w) F) (v : Fin w → F) :
    truncate hb (G *ᵥ v) = G.submatrix (Fin.castLE hb) id *ᵥ v := by
  funext r
  rfl

/-- The quotient factor of a chart has a model with source width `p`. Let `A`, `B` be matrices
over `ℚ` whose rows together are linearly independent, let `H` be a matrix over `F` with
`(A - H B) L = 0`, and let `x_h`, `y_h` be vectors. Then the family `(A - H B) (x_h + L y_h)` has a
model built on `(x_h, y_h)` with source width `p`: after a change of basis `G` over `ℚ`, its first
`b` coordinates are `(G_{<b} A) x_h - G_{<b} H (B x_h)`. -/
theorem hasModel_quotientMap {n p f : ℕ} {A : Matrix (Fin f) (Fin n) ℚ}
    {B : Matrix (Fin p) (Fin n) ℚ} (hAB : LinearIndependent ℚ (fromRows A B).row)
    (H : Matrix (Fin f) (Fin p) F) (L : Matrix (Fin n) (Fin n) F)
    (hΨL : quotientMap A B H * L = 0) (x y : Fin q → Fin n → F) :
    HasModel (K := ℚ) (fun h => Sum.elim (x h) (y h))
      (fun h => quotientMap A B H *ᵥ (x h + L *ᵥ y h)) p fun _ _ => True := by
  classical
  intro G hG b hb
  set C := G.submatrix (Fin.castLE hb) id
  refine ⟨fromBlocks (C * A) 0 B 0, -(C.map (algebraMap ℚ F)) * H, ?_, trivial, ?_⟩
  · refine exists_mul_eq_one_of_linearIndependent _ ?_
    have hrows := linearIndependent_fromRows_mul A B hAB C
      (linearIndependent_row_submatrix_castLE G hG hb)
    rw [linearIndependent_row_iff'] at hrows ⊢
    intro g hg
    refine hrows g ?_
    funext c
    have := congrFun hg (Sum.inl c)
    rw [Matrix.vecMul_fromBlocks] at this
    simpa [Matrix.vecMul_fromRows] using this
  · intro h
    dsimp only
    have hz : quotientMap A B H *ᵥ (L *ᵥ y h) = 0 := by
      rw [Matrix.mulVec_mulVec, hΨL, Matrix.zero_mulVec]
    rw [truncate_mulVec, Matrix.mulVec_add, hz, add_zero, Matrix.fromBlocks_map,
      Matrix.fromBlocks_mulVec]
    have hC : (G.map (algebraMap ℚ F)).submatrix (Fin.castLE hb) id = C.map (algebraMap ℚ F) := rfl
    rw [hC]
    have hx : (Sum.elim (x h) (y h) ∘ Sum.inl) = x h := rfl
    funext r
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec,
      add_zero, Pi.add_apply, hx, Matrix.map_mul]
    have e : C.map (algebraMap ℚ F) *ᵥ ((H * B.map (algebraMap ℚ F)) *ᵥ x h) =
        (C.map (algebraMap ℚ F) * H) *ᵥ (B.map (algebraMap ℚ F) *ᵥ x h) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [quotientMap, Matrix.sub_mulVec, Matrix.mulVec_sub, Pi.sub_apply, e, Matrix.neg_mul,
      Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec_mulVec (x h) (C.map (algebraMap ℚ F))]
    exact sub_eq_add_neg (G := F) _ _

/-- The shift vector of a partial quotient: its coordinate `t < s` is `(B L y)_t` and its
coordinate `t ≥ s` is `-(B x)_t`, written as a matrix over `F` applied to `(y, D x)`, where `D`
consists of the rows `s, …, p - 1` of `B`. -/
noncomputable def shiftMatrix {n p : ℕ} (B : Matrix (Fin p) (Fin n) ℚ)
    (L : Matrix (Fin n) (Fin n) F) (s : ℕ) : Matrix (Fin p) (Fin (n + (p - s))) F :=
  Matrix.of fun t c => Fin.addCases (motive := fun _ => F)
    (fun c' => if (t : ℕ) < s then (B.map (algebraMap ℚ F) * L) t c' else 0)
    (fun t' => if (t : ℕ) = s + t' then -1 else 0) c

theorem shiftMatrix_mulVec {n p s : ℕ} (hs : s ≤ p) (B : Matrix (Fin p) (Fin n) ℚ)
    (L : Matrix (Fin n) (Fin n) F) (x y : Fin n → F) :
    shiftMatrix B L s *ᵥ Fin.append y
      ((B.submatrix (fun t : Fin (p - s) => (⟨s + t, by omega⟩ : Fin p)) id).map
        (algebraMap ℚ F) *ᵥ x) =
      fun t : Fin p => if (t : ℕ) < s then (B.map (algebraMap ℚ F) *ᵥ (L *ᵥ y)) t
        else -(B.map (algebraMap ℚ F) *ᵥ x) t := by
  funext t
  simp only [shiftMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, ite_mul, zero_mul,
    neg_mul, one_mul]
  by_cases ht : (t : ℕ) < s
  · simp only [ht, ite_true]
    have : ∀ t' : Fin (p - s), ¬ (t : ℕ) = s + t' := fun t' => by omega
    simp only [this, ite_false, Finset.sum_const_zero, add_zero]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · simp only [ht, ite_false, Finset.sum_const_zero, zero_add]
    have hts : s ≤ (t : ℕ) := by omega
    rw [Finset.sum_eq_single ⟨(t : ℕ) - s, by omega⟩]
    · have hidx : (⟨s + ((t : ℕ) - s), by omega⟩ : Fin p) = t := Fin.ext (by simp; omega)
      split_ifs with hc
      · simp only [Matrix.submatrix_apply, Matrix.map_apply, id, hidx]
      · exact absurd (by simp; omega) hc
    · intro b _ hb
      have : ¬ (t : ℕ) = s + b := fun e => hb (Fin.ext (by simp; omega))
      simp [this]
    · simp

/-- The partial quotient applied to a shifted vector. Let `A`, `B`, `H` satisfy `A L = H B L`, and
write `G_s` for the first `s` rows of `B`. Then the partial quotient with `s` restored directions
maps `x + L y` to `(A x, G_s x) + N ζ`, where `N` has the rows of `H` followed by the first `s` unit
rows, and `ζ_t = (B L y)_t` for `t < s` and `ζ_t = -(B x)_t` for `t ≥ s`. -/
theorem partialQuotient_mulVec {n p f s : ℕ} (hs : s ≤ p) {A : Matrix (Fin f) (Fin n) ℚ}
    {B : Matrix (Fin p) (Fin n) ℚ} {H : Matrix (Fin f) (Fin p) F} {L : Matrix (Fin n) (Fin n) F}
    (hAL : A.map (algebraMap ℚ F) * L = H * (B.map (algebraMap ℚ F) * L)) (x y : Fin n → F) :
    partialQuotient A B H hs *ᵥ (x + L *ᵥ y) =
      (stackRows A (B.submatrix (Fin.castLE hs) id)).map (algebraMap ℚ F) *ᵥ x +
        stackRows H ((1 : Matrix (Fin p) (Fin p) F).submatrix (Fin.castLE hs) id) *ᵥ
          fun t : Fin p => if (t : ℕ) < s then (B.map (algebraMap ℚ F) *ᵥ (L *ᵥ y)) t
            else -(B.map (algebraMap ℚ F) *ᵥ x) t := by
  set ζ : Fin p → F := fun t => if (t : ℕ) < s then (B.map (algebraMap ℚ F) *ᵥ (L *ᵥ y)) t
    else -(B.map (algebraMap ℚ F) *ᵥ x) t
  have hALy : A.map (algebraMap ℚ F) *ᵥ (L *ᵥ y) =
      H *ᵥ (B.map (algebraMap ℚ F) *ᵥ (L *ᵥ y)) := by
    rw [Matrix.mulVec_mulVec, hAL, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hζ : ζ = B.map (algebraMap ℚ F) *ᵥ (L *ᵥ y) -
      keep (highSet p s) *ᵥ (B.map (algebraMap ℚ F) *ᵥ (L *ᵥ y)) -
        keep (highSet p s) *ᵥ (B.map (algebraMap ℚ F) *ᵥ x) := by
    funext t
    simp only [ζ, keep_mulVec, mask, highSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Pi.sub_apply]
    by_cases ht : (t : ℕ) < s
    · have : ¬ s ≤ (t : ℕ) := by omega
      simp [ht, this]
    · have : s ≤ (t : ℕ) := by omega
      simp [ht, this]
  have hX : (A.map (algebraMap ℚ F) - H * keep (highSet p s) * B.map (algebraMap ℚ F)) *ᵥ
      (x + L *ᵥ y) = A.map (algebraMap ℚ F) *ᵥ x + H *ᵥ ζ := by
    rw [hζ, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_add, hALy]
    simp only [← Matrix.mulVec_mulVec]
    abel
  funext r
  refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r
  · rw [partialQuotient, stackRows_mulVec, Fin.append_left, hX, Pi.add_apply, Pi.add_apply,
      stackRows_mulVec, Fin.append_left]
    congr 1
    simp [Matrix.mulVec, dotProduct]
  · rw [partialQuotient, stackRows_mulVec, Fin.append_right, Pi.add_apply, stackRows_mulVec,
      Fin.append_right]
    have hr₂ : ((Fin.castLE hs r₂ : Fin p) : ℕ) < s := by simp
    have hE : ((1 : Matrix (Fin p) (Fin p) F).submatrix (Fin.castLE hs) id *ᵥ ζ) r₂ =
        (B.map (algebraMap ℚ F) *ᵥ (L *ᵥ y)) (Fin.castLE hs r₂) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ζ, hr₂]
    rw [hE, Matrix.mulVec_add, Pi.add_apply]
    congr 1
    simp [Matrix.mulVec, dotProduct]

omit [Field F] [Algebra ℚ F] in
/-- The image of a stacked matrix is the stack of the images. -/
theorem stackRows_map {f m n : ℕ} {R : Type*} (A : Matrix (Fin f) (Fin n) R)
    (B : Matrix (Fin m) (Fin n) R) (φ : R → F) :
    (stackRows A B).map φ = stackRows (A.map φ) (B.map φ) := by
  ext r c
  refine Fin.addCases (fun r => ?_) (fun t => ?_) r <;> simp

/-- The rows of the matrix of a retained model are linearly independent: the rows `(X, 0)` and
`(D, 0)` acting on `x`, where the rows of `X` and `D` together are independent, and the unit rows
`(0, e_c)` acting on `y`. -/
theorem linearIndependent_retainedRows {n b d : ℕ} (X : Matrix (Fin b) (Fin n) ℚ)
    (D : Matrix (Fin d) (Fin n) ℚ) (hXD : LinearIndependent ℚ (fromRows X D).row) :
    LinearIndependent ℚ (fromBlocks X 0 (stackRows (0 : Matrix (Fin n) (Fin n) ℚ) D)
      (stackRows (1 : Matrix (Fin n) (Fin n) ℚ) 0)).row := by
  rw [linearIndependent_row_iff'] at hXD ⊢
  intro g hg
  rw [Matrix.vecMul_fromBlocks] at hg
  have hg₁ := congrArg (fun v => v ∘ Sum.inl) hg
  have hg₂ := congrArg (fun v => v ∘ Sum.inr) hg
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.vecMul_zero, zero_add,
    vecMul_stackRows, Matrix.vecMul_one, add_zero] at hg₁ hg₂
  have hY : g ∘ Sum.inr ∘ Fin.castAdd d = 0 := by
    funext c
    have := congrFun hg₂ c
    simpa [Function.comp_def] using this
  have h0 := hXD (Sum.elim (g ∘ Sum.inl) (g ∘ Sum.inr ∘ Fin.natAdd n)) (by
    rw [Matrix.vecMul_fromRows]
    funext c
    have := congrFun hg₁ c
    simpa [Function.comp_def] using this)
  funext r
  rcases r with r | c
  · exact congrFun h0 (Sum.inl r)
  · refine Fin.addCases (fun c' => ?_) (fun t => ?_) c
    · exact congrFun hY c'
    · exact congrFun h0 (Sum.inr t)

/-- The partial quotient factor of a chart has a model with source width `n + (p - s)`. Let `A`,
`B` be matrices over `ℚ` whose rows together are linearly independent, and `H` a matrix over `F`
with `A L = H B L`. Then the family `P_s (x_h + L y_h)`, for the partial quotient `P_s` with `s`
restored directions, has a model built on `(x_h, y_h)` whose source vectors are `(y_h, D x_h)`,
where `D` consists of the rows `s, …, p - 1` of `B`. Its matrices `U` of width `b` have rank at most
`min(b, min(f + s, p))`. -/
theorem hasModel_partialQuotient {n p f s : ℕ} (hs : s ≤ p) {A : Matrix (Fin f) (Fin n) ℚ}
    {B : Matrix (Fin p) (Fin n) ℚ} (hAB : LinearIndependent ℚ (fromRows A B).row)
    (H : Matrix (Fin f) (Fin p) F) (L : Matrix (Fin n) (Fin n) F)
    (hAL : A.map (algebraMap ℚ F) * L = H * (B.map (algebraMap ℚ F) * L))
    (x y : Fin q → Fin n → F) :
    HasModel (K := ℚ) (fun h => Sum.elim (x h) (y h))
      (fun h => partialQuotient A B H hs *ᵥ (x h + L *ᵥ y h)) (n + (p - s))
      fun b U => U.rank ≤ min b (min (f + s) p) := by
  classical
  intro G hG b hb
  set C := G.submatrix (Fin.castLE hb) id
  set Gs := B.submatrix (Fin.castLE hs) id
  set D := B.submatrix (fun t : Fin (p - s) => (⟨s + t, by omega⟩ : Fin p)) id with hD
  set N := stackRows H ((1 : Matrix (Fin p) (Fin p) F).submatrix (Fin.castLE hs) id)
  refine ⟨fromBlocks (C * stackRows A Gs) 0 (stackRows (0 : Matrix (Fin n) (Fin n) ℚ) D)
    (stackRows (1 : Matrix (Fin n) (Fin n) ℚ) (0 : Matrix (Fin (p - s)) (Fin n) ℚ)),
    C.map (algebraMap ℚ F) * N * shiftMatrix B L s, ?_, ?_, ?_⟩
  · refine exists_mul_eq_one_of_linearIndependent _ (linearIndependent_retainedRows _ _ ?_)
    refine linearIndependent_fromRows_mul _ _ ?_ C (linearIndependent_row_submatrix_castLE G hG hb)
    rw [fromRows_stackRows_row_eq hs A B]
    exact hAB.comp _ (splitRows_injective f p s hs)
  · refine le_min ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
      (Matrix.rank_le_height _))) (le_min ?_ ?_)
    · exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
        (Matrix.rank_le_height _))
    · exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
        (Matrix.rank_le_width _))
  · intro h
    dsimp only
    have hξ : (fun t => ((fromBlocks (C * stackRows A Gs) 0
        (stackRows (0 : Matrix (Fin n) (Fin n) ℚ) D)
        (stackRows (1 : Matrix (Fin n) (Fin n) ℚ) (0 : Matrix (Fin (p - s)) (Fin n) ℚ))).map
          (algebraMap ℚ F) *ᵥ Sum.elim (x h) (y h)) (Sum.inr t)) =
        Fin.append (y h) (D.map (algebraMap ℚ F) *ᵥ x h) := by
      funext t
      rw [Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec, Sum.elim_inr]
      refine Fin.addCases (fun c => ?_) (fun t' => ?_) t <;>
        simp [stackRows_map, stackRows_mulVec, Function.comp_def]
    have hX : (fun r => ((fromBlocks (C * stackRows A Gs) 0
        (stackRows (0 : Matrix (Fin n) (Fin n) ℚ) D)
        (stackRows (1 : Matrix (Fin n) (Fin n) ℚ) (0 : Matrix (Fin (p - s)) (Fin n) ℚ))).map
          (algebraMap ℚ F) *ᵥ Sum.elim (x h) (y h)) (Sum.inl r)) =
        (C * stackRows A Gs).map (algebraMap ℚ F) *ᵥ x h := by
      funext r
      rw [Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec, Sum.elim_inl]
      simp [Function.comp_def]
    rw [hξ, hX, truncate_mulVec, partialQuotient_mulVec hs hAL, hD,
      ← shiftMatrix_mulVec hs B L (x h) (y h)]
    have hC : (G.map (algebraMap ℚ F)).submatrix (Fin.castLE hb) id = C.map (algebraMap ℚ F) := rfl
    rw [hC, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.map_mul, Matrix.mul_assoc]

/-- The partial quotient factor of a chart without free coordinates has a model with source width
`n`. If `f = 0`, the family `P_s (x_h + L y_h)` has a model built on `(x_h, y_h)` whose source
vectors are the `y_h`, with matrices `U` of width `b` of rank at most `min(b, min(f + s, p))`. -/
theorem hasModel_partialQuotient_of_eq_zero {n p f s : ℕ} (hf : f = 0) (hs : s ≤ p)
    {A : Matrix (Fin f) (Fin n) ℚ} {B : Matrix (Fin p) (Fin n) ℚ}
    (hAB : LinearIndependent ℚ (fromRows A B).row) (H : Matrix (Fin f) (Fin p) F)
    (L : Matrix (Fin n) (Fin n) F)
    (hAL : A.map (algebraMap ℚ F) * L = H * (B.map (algebraMap ℚ F) * L))
    (x y : Fin q → Fin n → F) :
    HasModel (K := ℚ) (fun h => Sum.elim (x h) (y h))
      (fun h => partialQuotient A B H hs *ᵥ (x h + L *ᵥ y h)) n
      fun b U => U.rank ≤ min b (min (f + s) p) := by
  classical
  intro G hG b hb
  set C := G.submatrix (Fin.castLE hb) id
  set Gs := B.submatrix (Fin.castLE hs) id
  set N := stackRows H ((1 : Matrix (Fin p) (Fin p) F).submatrix (Fin.castLE hs) id)
  set K₀ : Matrix (Fin p) (Fin n) F :=
    Matrix.of fun t c => if (t : ℕ) < s then (B.map (algebraMap ℚ F) * L) t c else 0
  refine ⟨fromBlocks (C * stackRows A Gs) 0 (0 : Matrix (Fin n) (Fin n) ℚ) 1,
    C.map (algebraMap ℚ F) * N * K₀, ?_, ?_, ?_⟩
  · refine exists_mul_eq_one_of_linearIndependent _ ?_
    have hX : LinearIndependent ℚ (C * stackRows A Gs).row := by
      have h1 := linearIndependent_fromRows_mul (stackRows A Gs)
        (B.submatrix (fun t : Fin (p - s) => (⟨s + t, by omega⟩ : Fin p)) id) (by
          rw [fromRows_stackRows_row_eq hs A B]
          exact hAB.comp _ (splitRows_injective f p s hs)) C
        (linearIndependent_row_submatrix_castLE G hG hb)
      exact h1.comp (Sum.inl) Sum.inl_injective
    rw [linearIndependent_row_iff'] at hX ⊢
    intro g hg
    rw [Matrix.vecMul_fromBlocks] at hg
    have hg₁ := congrArg (fun v => v ∘ Sum.inl) hg
    have hg₂ := congrArg (fun v => v ∘ Sum.inr) hg
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.vecMul_zero, add_zero, zero_add,
      Matrix.vecMul_one] at hg₁ hg₂
    have h0 := hX _ hg₁
    funext r
    rcases r with r | c
    · exact congrFun h0 r
    · exact congrFun hg₂ c
  · refine le_min ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
      (Matrix.rank_le_height _))) (le_min ?_ ?_)
    · exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
        (Matrix.rank_le_height _))
    · exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
        (Matrix.rank_le_width _))
  · intro h
    dsimp only
    have hN : N *ᵥ (fun t : Fin p => if (t : ℕ) < s then
        (B.map (algebraMap ℚ F) *ᵥ (L *ᵥ y h)) t else -(B.map (algebraMap ℚ F) *ᵥ x h) t) =
        N *ᵥ (K₀ *ᵥ y h) := by
      funext r
      refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r
      · exact absurd r₁.2 (by omega)
      · have hr₂ : ((Fin.castLE hs r₂ : Fin p) : ℕ) < s := by simp
        have hE' : ∀ v : Fin p → F,
            ((1 : Matrix (Fin p) (Fin p) F).submatrix (Fin.castLE hs) id *ᵥ v) r₂ =
              v (Fin.castLE hs r₂) := by
          intro v
          simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
        simp only [N, stackRows_mulVec, Fin.append_right]
        rw [hE', hE']
        simp only [hr₂, ite_true, K₀, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    have hX : (fun r => ((fromBlocks (C * stackRows A Gs) 0 (0 : Matrix (Fin n) (Fin n) ℚ)
        1).map (algebraMap ℚ F) *ᵥ
        Sum.elim (x h) (y h)) (Sum.inl r)) =
        (C * stackRows A Gs).map (algebraMap ℚ F) *ᵥ x h := by
      funext r
      rw [Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec, Sum.elim_inl]
      simp [Function.comp_def]
    have hY : (fun t => ((fromBlocks (C * stackRows A Gs) 0 (0 : Matrix (Fin n) (Fin n) ℚ)
        1).map (algebraMap ℚ F) *ᵥ
        Sum.elim (x h) (y h)) (Sum.inr t)) = y h := by
      funext t
      rw [Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec, Sum.elim_inr]
      simp [Function.comp_def, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [hX, hY, truncate_mulVec, partialQuotient_mulVec hs hAL, hN]
    have hC : (G.map (algebraMap ℚ F)).submatrix (Fin.castLE hb) id = C.map (algebraMap ℚ F) := rfl
    rw [hC, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.map_mul, Matrix.mul_assoc]

end ChartModels

/-- The vector `(x_{mh}, y_{mh})` of the core factors of mode `m` and term `h` of side `s` and of the
opposite side. -/
noncomputable def coreVectors (s : Fin 2) (m : Fin 3) (h : Fin q) :
    Fin (explicitShape.n m) ⊕ Fin (explicitShape.n m) → Explicit.GenericField :=
  Sum.elim (Explicit.genericParams.x s m h) (Explicit.genericParams.x (opp s) m h)

/-- The core factors of all three modes of side `s` and of the opposite side, over all terms, have
algebraically independent coordinates over `ℚ`. -/
theorem algebraicIndependent_coreVectors (s : Fin 2) :
    AlgebraicIndependent ℚ fun c : Fin q × ((Fin (explicitShape.n 0) ⊕ Fin (explicitShape.n 0)) ⊕
      (Fin (explicitShape.n 1) ⊕ Fin (explicitShape.n 1)) ⊕
        (Fin (explicitShape.n 2) ⊕ Fin (explicitShape.n 2))) =>
      Sum.elim (coreVectors s 0 c.1) (Sum.elim (coreVectors s 1 c.1) (coreVectors s 2 c.1)) c.2 := by
  have hs : s ≠ opp s := by fin_cases s <;> decide
  let g : Fin q × ((Fin (explicitShape.n 0) ⊕ Fin (explicitShape.n 0)) ⊕
      (Fin (explicitShape.n 1) ⊕ Fin (explicitShape.n 1)) ⊕
        (Fin (explicitShape.n 2) ⊕ Fin (explicitShape.n 2))) → explicitShape.CoreVar
    | (h, Sum.inl (Sum.inl d)) => ⟨s, 0, h, d⟩
    | (h, Sum.inl (Sum.inr d)) => ⟨opp s, 0, h, d⟩
    | (h, Sum.inr (Sum.inl (Sum.inl d))) => ⟨s, 1, h, d⟩
    | (h, Sum.inr (Sum.inl (Sum.inr d))) => ⟨opp s, 1, h, d⟩
    | (h, Sum.inr (Sum.inr (Sum.inl d))) => ⟨s, 2, h, d⟩
    | (h, Sum.inr (Sum.inr (Sum.inr d))) => ⟨opp s, 2, h, d⟩
  have hg : Function.Injective g := by
    rintro ⟨h, (d | d) | (d | d) | (d | d)⟩ ⟨h', (d' | d') | (d' | d') | (d' | d')⟩ e <;>
      simp only [g, Sigma.mk.inj_iff, heq_eq_eq, true_and] at e <;>
      first
        | (obtain ⟨rfl, rfl⟩ := e; rfl)
        | exact absurd e.1 hs
        | exact absurd e.1 hs.symm
        | exact absurd e.1 (by decide)
  have := Explicit.algebraicIndependent_genericParams.comp g hg
  convert this using 1
  funext c
  rcases c with ⟨h, (d | d) | (d | d) | (d | d)⟩ <;> rfl


/-! ## The explicit pair -/

section Explicit

open Explicit

/-- Quotient charts of the three maps `L_i` over the algebraic closure `F` of `ℚ(z)`: for each mode
`i`, matrices `A_i` and `B_i` over `ℚ` and `H_i` over `F` as in `exists_quotientChart`. -/
structure Charts (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
    GenericField) where
  /-- The rational rows completing `B_i`. -/
  A : (i : Fin 3) → Matrix (Fin (explicitShape.n i - (L i).rank)) (Fin (explicitShape.n i)) ℚ
  /-- The rational rows independent on the image of `L_i`. -/
  B : (i : Fin 3) → Matrix (Fin (L i).rank) (Fin (explicitShape.n i)) ℚ
  /-- The graph of the image of `L_i` in the coordinates `(A_i v, B_i v)`. -/
  H : (i : Fin 3) → Matrix (Fin (explicitShape.n i - (L i).rank)) (Fin (L i).rank) GenericField
  indep : ∀ i, LinearIndependent ℚ (fromRows (A i) (B i)).row
  mul_eq : ∀ i, (A i).map (algebraMap ℚ GenericField) * L i =
    H i * ((B i).map (algebraMap ℚ GenericField) * L i)
  ker : ∀ i (v : Fin (explicitShape.n i) → GenericField),
    (A i).map (algebraMap ℚ GenericField) *ᵥ v =
      H i *ᵥ ((B i).map (algebraMap ℚ GenericField) *ᵥ v) → ∃ w, v = L i *ᵥ w

/-- A model with a weaker property is a model. -/
theorem HasModel.mono {F K : Type*} [Field F] [Field K] [Algebra K F] {q' w σ : ℕ} {κ : Type*}
    [Fintype κ] {z : Fin q' → κ → F} {u : Fin q' → Fin w → F}
    {good good' : (b : ℕ) → Matrix (Fin b) (Fin σ) F → Prop} (h : HasModel (K := K) z u σ good)
    (hg : ∀ b U, good b U → good' b U) : HasModel (K := K) z u σ good' := by
  intro G hG b hb
  obtain ⟨T, U, hT, hU, heq⟩ := h G hG b hb
  exact ⟨T, U, hT, hg b U hU, heq⟩

variable (s : Fin 2)
  (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i)) GenericField)

/-- The quotient factor of mode `m`: the vectors `Ψ_m (x_{mh} + L_m y_{mh})`, for the quotient
map `Ψ_m = A_m - H_m B_m` of a chart. -/
noncomputable def quotientFactor (C : Charts L) (m : Fin 3) (h : Fin q) :
    Fin (explicitShape.n m - (L m).rank) → GenericField :=
  quotientMap (C.A m) (C.B m) (C.H m) *ᵥ
    (genericParams.x s m h + L m *ᵥ genericParams.x (opp s) m h)

/-- The model of a quotient factor. -/
theorem hasModel_quotientFactor (C : Charts L) (m : Fin 3) :
    HasModel (K := ℚ) (coreVectors s m) (quotientFactor s L C m) (L m).rank fun _ _ => True :=
  hasModel_quotientMap (C.indep m) (C.H m) (L m) (quotientMap_mul_eq_zero (C.mul_eq m))
    (fun h => genericParams.x s m h) (fun h => genericParams.x (opp s) m h)

/-- The recurrence in quotient boxes without a retained mode bounds the tangent space at the
quotient factors. Let `L_i` be maps over the algebraic closure `F` of `ℚ(z)` with profile `p` and
quotient charts `C`. Then the bottom value at the widths `f_i = n_i - p_i` is at most the dimension
of the tangent space at `∑_h Ψ_0 x_{0h} ⊗ Ψ_1 x_{1h} ⊗ Ψ_2 x_{2h}`. -/
theorem bottom_none_le_finrank_cpTangent (C : Charts L) :
    bottom 2200 2116 ((L 0).rank, (L 1).rank, (L 2).rank)
        (stripWidths ((L 0).rank, (L 1).rank, (L 2).rank) none) none 0 ≤
      finrank GenericField (cpTangent (quotientFactor s L C 0) (quotientFactor s L C 1)
        (quotientFactor s L C 2)) := by
  have := finTrdeg_genericField
  have hnone : ∀ m : ℕ, (none : Option ℕ) ≠ some m := fun m => by simp
  exact bottom_le_finrank_cpTangent_of_models (K := ℚ) _ none 0 (fun m h => absurd h (hnone m))
    _ _ _ (algebraicIndependent_coreVectors s) _ _ _
    ⟨fun h => absurd h (hnone 0), fun _ => hasModel_quotientFactor s L C 0⟩
    ⟨fun h => absurd h (hnone 1), fun _ => hasModel_quotientFactor s L C 1⟩
    ⟨fun h => absurd h (hnone 2), fun _ => hasModel_quotientFactor s L C 2⟩

/-- The start of mode `i` with `k` restored image directions: the state `k e_i` of the recurrence
of restored images, together with the caps, the largest widths, the retained mode and the source
width of the recurrence in quotient boxes that bounds the rank there. The widths are `f_i + k` in
mode `i` and `f_m` elsewhere, the caps are `min(f_i + k, p_i)` in mode `i` and `p_m` elsewhere, and
the source width is `n_i + p_i - k`, or `n_i` if `f_i = 0`. -/
def modeStart (p : Profile) (i k : ℕ) : ExtraSeed :=
  let f := corank p
  let widths := mk3 fun m => if m = i then f m + k else f m
  { state := mk3 fun m => if m = i then k else 0
    caps := mk3 fun m => if m = i then min (widths.get i) (p.get i) else p.get m
    widths := widths
    mode := i
    source := if f i ≠ 0 then width i + (p.get i - k) else width i }

/-- The partial quotient factor of mode `i` with `k` restored directions: the vectors
`P_k (x_{ih} + L_i y_{ih})` for the partial quotient `P_k` of a chart. -/
noncomputable def partialFactor (C : Charts L) (i : Fin 3) {k : ℕ} (hk : k ≤ (L i).rank)
    (h : Fin q) : Fin (explicitShape.n i - (L i).rank + k) → GenericField :=
  partialQuotient (C.A i) (C.B i) (C.H i) hk *ᵥ
    (genericParams.x s i h + L i *ᵥ genericParams.x (opp s) i h)

/-- The model of a partial quotient factor. Its source width is `n_i + p_i - k`, or `n_i` if
`f_i = 0`, and its matrices `U` of width `b` have rank at most `min(b, min(f_i + k, p_i))`. -/
theorem hasModel_partialFactor (C : Charts L) (i : Fin 3) {k : ℕ} (hk : k ≤ (L i).rank) :
    HasModel (K := ℚ) (coreVectors s i) (partialFactor s L C i hk)
      (if explicitShape.n i - (L i).rank ≠ 0 then explicitShape.n i + ((L i).rank - k)
        else explicitShape.n i)
      fun b U => U.rank ≤ min b (min (explicitShape.n i - (L i).rank + k) (L i).rank) := by
  by_cases hf : explicitShape.n i - (L i).rank = 0
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hf))]
    exact hasModel_partialQuotient_of_eq_zero hf hk (C.indep i) (C.H i) (L i) (C.mul_eq i)
      (fun h => genericParams.x s i h) (fun h => genericParams.x (opp s) i h)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
    exact hasModel_partialQuotient hk (C.indep i) (C.H i) (L i) (C.mul_eq i)
      (fun h => genericParams.x s i h) (fun h => genericParams.x (opp s) i h)

/-- The source width of a start bounds its cap. -/
theorem caps_le_source (i : Fin 3) (k : ℕ) :
    min (explicitShape.n i - (L i).rank + k) (L i).rank ≤
      (if explicitShape.n i - (L i).rank ≠ 0 then explicitShape.n i + ((L i).rank - k)
        else explicitShape.n i) := by
  have := (L i).rank_le_height
  split_ifs <;> omega

/-- The recurrence in quotient boxes of the start of mode `0` with `k` restored directions bounds
the tangent space at the partial quotient factor of mode `0` and the quotient factors of the
modes `1` and `2`. -/
theorem bottom_modeStart_zero_le (C : Charts L) {k : ℕ} (hk : k ≤ (L 0).rank) :
    bottom 2200 2116 (modeStart ((L 0).rank, (L 1).rank, (L 2).rank) 0 k).caps
        (modeStart ((L 0).rank, (L 1).rank, (L 2).rank) 0 k).widths (some 0)
        (modeStart ((L 0).rank, (L 1).rank, (L 2).rank) 0 k).source ≤
      finrank GenericField (cpTangent (partialFactor s L C 0 hk) (quotientFactor s L C 1)
        (quotientFactor s L C 2)) := by
  have := finTrdeg_genericField
  refine bottom_le_finrank_cpTangent_of_models (K := ℚ) _ (some 0) _ ?_ _ _ _
    (algebraicIndependent_coreVectors s) _ _ _
    ⟨fun _ => (hasModel_partialFactor s L C 0 hk).mono fun _ _ hU => hU,
      fun h => absurd rfl h⟩
    ⟨fun h => absurd h (by simp), fun _ => hasModel_quotientFactor s L C 1⟩
    ⟨fun h => absurd h (by simp), fun _ => hasModel_quotientFactor s L C 2⟩
  intro m hm
  obtain rfl := (Option.some.inj hm).symm
  exact caps_le_source L 0 k

/-- The recurrence in quotient boxes of the start of mode `1` with `k` restored directions bounds
the tangent space at the partial quotient factor of mode `1` and the quotient factors of the
modes `0` and `2`. -/
theorem bottom_modeStart_one_le (C : Charts L) {k : ℕ} (hk : k ≤ (L 1).rank) :
    bottom 2200 2116 (modeStart ((L 0).rank, (L 1).rank, (L 2).rank) 1 k).caps
        (modeStart ((L 0).rank, (L 1).rank, (L 2).rank) 1 k).widths (some 1)
        (modeStart ((L 0).rank, (L 1).rank, (L 2).rank) 1 k).source ≤
      finrank GenericField (cpTangent (quotientFactor s L C 0) (partialFactor s L C 1 hk)
        (quotientFactor s L C 2)) := by
  have := finTrdeg_genericField
  refine bottom_le_finrank_cpTangent_of_models (K := ℚ) _ (some 1) _ ?_ _ _ _
    (algebraicIndependent_coreVectors s) _ _ _
    ⟨fun h => absurd h (by simp), fun _ => hasModel_quotientFactor s L C 0⟩
    ⟨fun _ => (hasModel_partialFactor s L C 1 hk).mono fun _ _ hU => hU,
      fun h => absurd rfl h⟩
    ⟨fun h => absurd h (by simp), fun _ => hasModel_quotientFactor s L C 2⟩
  intro m hm
  obtain rfl := (Option.some.inj hm).symm
  exact caps_le_source L 1 k

/-- The recurrence in quotient boxes of the start of mode `2` with `k` restored directions bounds
the tangent space at the partial quotient factor of mode `2` and the quotient factors of the
modes `0` and `1`. -/
theorem bottom_modeStart_two_le (C : Charts L) {k : ℕ} (hk : k ≤ (L 2).rank) :
    bottom 2200 2116 (modeStart ((L 0).rank, (L 1).rank, (L 2).rank) 2 k).caps
        (modeStart ((L 0).rank, (L 1).rank, (L 2).rank) 2 k).widths (some 2)
        (modeStart ((L 0).rank, (L 1).rank, (L 2).rank) 2 k).source ≤
      finrank GenericField (cpTangent (quotientFactor s L C 0) (quotientFactor s L C 1)
        (partialFactor s L C 2 hk)) := by
  have := finTrdeg_genericField
  refine bottom_le_finrank_cpTangent_of_models (K := ℚ) _ (some 2) _ ?_ _ _ _
    (algebraicIndependent_coreVectors s) _ _ _
    ⟨fun h => absurd h (by simp), fun _ => hasModel_quotientFactor s L C 0⟩
    ⟨fun h => absurd h (by simp), fun _ => hasModel_quotientFactor s L C 1⟩
    ⟨fun _ => (hasModel_partialFactor s L C 2 hk).mono fun _ _ hU => hU,
      fun h => absurd rfl h⟩
  intro m hm
  obtain rfl := (Option.some.inj hm).symm
  exact caps_le_source L 2 k

end Explicit

end OpenTanuki.Additivity.ExplicitPair.StripBound
