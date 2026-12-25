import OpenTanuki.Additivity.ExplicitPair.StripBounds.AugmentedQuotient
import OpenTanuki.Additivity.ExplicitPair.StripBounds.AugmentedIndividual

/-!
# Strip bounds: the joint bound `augmented` is a lower bound for the gains

Fix a side `s` and maps `L_i` over the algebraic closure `F` of `ℚ(z)`, of ranks `p_i` and
coranks `f_i = n_i - p_i`, where `n = (12, 12, 13)`. In the recurrence of restored images, the
step for two modes `j ≠ k` with `a ≤ p_j` and `b ≤ p_k` restored image directions gains the
dimension of the box projection of the span of the matrices `Z_j A Z_kᵀ`. Here
`Z_i = (Φ_i; Γ_i)` stacks an annihilator `Φ_i` of the image of `L_i` and a square matrix `Γ_i`
over `ℚ`, and `A` runs over the pair products `x_{jh} x_{kh}ᵀ` and the shifted sums
`(L_j y_{jh}) x_{kh}ᵀ + x_{jh} (L_k y_{kh})ᵀ` of `imageFamily`, with `x` the generic core factors
of side `s` and `y` those of the opposite side.

The truncation to the box identifies this gain with the dimension `R₀` of the joint span of
`shiftGens` for `P = (Φ_j; Γ_j^{(a)})`, `Q = (Φ_k; Γ_k^{(b)})`, `A = Γ_j^{(a)} L_j` and
`B = Γ_k^{(b)} L_k`, where `Γ^{(a)}` keeps the first `a` rows (`finrank_boxProj_span_eq`).

The function `augmented` of `ProfileChecks/PairTests.lean` tests trial ranks from a lower bound
and accepts the first trial at which the individual count and every grouped count of linear
conditions fit in the budget. Its search returns at most every rank at which these conditions
hold (`augmented_le`). For the generic modified cores, the individual bound of
`StripBounds/AugmentedIndividual.lean` and the group bounds of `StripBounds/AugmentedCount.lean`,
with the quotient bounds of `StripBounds/AugmentedQuotient.lean`, show that the conditions hold
at `R₀`. Hence `augmented`, with a partial cut or at full widths, is at most the gain
(`augmented_le_imageGain`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- A left fold of `max acc (F x)` is at most `M` when the start and every value are. -/
theorem foldl_max_map_le {α : Type*} (F : α → ℕ) {M : ℕ} :
    ∀ (l : List α) (init : ℕ), init ≤ M → (∀ x ∈ l, F x ≤ M) →
      l.foldl (fun acc x => max acc (F x)) init ≤ M
  | [], _, h, _ => h
  | x :: l, init, h, hl => by
    rw [List.foldl_cons]
    exact foldl_max_map_le F l _ (max_le h (hl x (List.mem_cons_self ..)))
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-- Soundness of the search of `augmented`. Let `R` be at least `lower`. Suppose that, unless the
test degenerates, the individual count of linear conditions at the trial rank `R` fits in the
budget, and that for every group size `k` with `2 ≤ k` up to the largest group size the grouped
count fits in the budget. Then `augmented` is at most `R`. -/
theorem augmented_le {n m nOther mOther p r a b lower R : ℕ} {full : Bool}
    (hlower : lower ≤ R)
    (hind : ¬(n - p + a = 0 ∨ m - r + b = 0 ∨ (!full && (a == 0 || b == 0)) = true) →
      (if 0 < q + lower - R then a + b + 1 + ordinary (q - 1) (n - 1) (m - 1) (n - p + a - 1)
          (m - r + b - 1) ((n - p) * (p - a) + (m - r) * (r - b)) -
          (if n - p = 0 then 1 else 0) - (if m - r = 0 then 1 else 0) - R else 0) +
        (q + lower - R - 1) * (a + b + 1 + ordinary (q - 1) (n - 1) (m - 1) (n - p + a - 1)
          (m - r + b - 1) ((n - p) * (p - a) + (m - r) * (r - b)) -
          (if n - p = 0 then 1 else 0) - (if m - r = 0 then 1 else 0) +
          (if 2 ≤ (if full then min (min n m) 8 else min (min a b) 8) then
            (R + ordinary (q - 2) (n - 2) (m - 2) (n - p + a - 2) (m - r + b - 2)
              ((n - p) * (p - a) + (m - r) * (r - b)) + 1 -
              2 * min q ((n - p + a) * (m - r + b))) / 2 else 0) - R) ≤
        (if full then p * (n + nOther - p) + r * (m + mOther - r)
          else (n - p) * p + a * nOther + (m - r) * r + b * mOther))
    (hgroups : ∀ k, 2 ≤ k → k ≤ (if full then min (min n m) 8 else min (min a b) 8) →
      (q + lower - R) / k * (k * (a + b) + ordinary (q - k) (n - k) (m - k) (n - p + a - k)
        (m - r + b - k) ((n - p) * (p - a) + (m - r) * (r - b)) - R -
          overlapPenalty k (n - p) (m - r)) ≤
        (if full then p * (n + nOther - p) + r * (m + mOther - r)
          else (n - p) * p + a * nOther + (m - r) * r + b * mOther)) :
    augmented n m nOther mOther p r a b lower full ≤ R := by
  cases full
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at hind hgroups
    unfold augmented
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact hlower
    · rename_i hdeg
      have hi := hind (by simpa using hdeg)
      refine StripBound.getD_find?_range'_le hlower fun _ => ?_
      refine decide_eq_true (foldl_max_map_le _ _ _ ?_ ?_)
      · first
          | (by_cases h2 : 2 ≤ min (min a b) 8 <;> simp only [h2, ↓reduceIte] at hi ⊢ <;> exact hi)
          | (by_cases h2 : 2 ≤ min (min n m) 8 <;> simp only [h2, ↓reduceIte] at hi ⊢ <;> exact hi)
      · intro x hx
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hk1, hk2⟩ := List.mem_range'_1.mp hk
        exact hgroups k hk1 (by omega)

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki OpenTanuki.Additivity.ExplicitPair.ProfileCheck

section Truncation

variable {F : Type*} [Field F]

/-- Keeping the first `f + a` rows and `f' + b` columns of a matrix. -/
def truncLin {f n f' n' a b : ℕ} (ha : a ≤ n) (hb : b ≤ n') :
    Matrix (Fin (f + n)) (Fin (f' + n')) F →ₗ[F] Matrix (Fin (f + a)) (Fin (f' + b)) F where
  toFun M := M.submatrix (Fin.castLE (Nat.add_le_add_left ha f))
    (Fin.castLE (Nat.add_le_add_left hb f'))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The truncation of the box projection of `u wᵀ` is the product of the truncated vectors. -/
theorem truncLin_boxProj_vecMulVec {f n f' n' a b : ℕ} (ha : a ≤ n) (hb : b ≤ n')
    (u : Fin (f + n) → F) (w : Fin (f' + n') → F) :
    truncLin ha hb (boxProj (initial (f + n) (f + a)) (initial (f' + n') (f' + b))
      (vecMulVec u w)) = vecMulVec (truncate (Nat.add_le_add_left ha f) u)
        (truncate (Nat.add_le_add_left hb f') w) := by
  ext r c
  show boxProj _ _ (vecMulVec u w) (Fin.castLE _ r) (Fin.castLE _ c) = _
  rw [boxProj_apply]
  simp [vecMulVec_apply, truncate, initial]

/-- The span of the box projections of the matrices `Z A Z'ᵀ` has the dimension of the span of
their truncations, the joint span of `shiftGens`. Here `Z = (Φ; G)` and `Z' = (Φ'; G')` with
`Φ L = 0` and `Φ' L' = 0`, and `A` runs over the pair products `x_h x'_hᵀ` and the shifted sums
`(L y_h) x'_hᵀ + x_h (L' y'_h)ᵀ`. -/
theorem finrank_boxProj_span_eq {f n f' n' a b q : ℕ} (ha : a ≤ n) (hb : b ≤ n')
    (Φ : Matrix (Fin f) (Fin n) F) (G : Matrix (Fin n) (Fin n) F)
    (Φ' : Matrix (Fin f') (Fin n') F) (G' : Matrix (Fin n') (Fin n') F)
    (Lj : Matrix (Fin n) (Fin n) F) (Lk : Matrix (Fin n') (Fin n') F) (hΦL : Φ * Lj = 0)
    (hΦL' : Φ' * Lk = 0) (x : Fin q → Fin n → F) (x' : Fin q → Fin n' → F)
    (y : Fin q → Fin n → F) (y' : Fin q → Fin n' → F)
    (fam : Fin q ⊕ Fin q → Matrix (Fin n) (Fin n') F)
    (hfam : ∀ t, fam t = Sum.elim (fun h => vecMulVec (x h) (x' h))
      (fun h => vecMulVec (Lj *ᵥ y h) (x' h) + vecMulVec (x h) (Lk *ᵥ y' h)) t) :
    finrank F ((Submodule.span F (Set.range fun t =>
        stackRows Φ G * fam t * (stackRows Φ' G')ᵀ)).map
        (boxProj (initial (f + n) (f + a)) (initial (f' + n') (f' + b)))) =
      finrank F (Submodule.span F (Set.range (shiftGens (stackRows Φ (G.submatrix
        (Fin.castLE ha) id)) (stackRows Φ' (G'.submatrix (Fin.castLE hb) id))
        (G.submatrix (Fin.castLE ha) id * Lj) (G'.submatrix (Fin.castLE hb) id * Lk) x x' y y'))) := by
  classical
  set B := (boxProj (initial (f + n) (f + a)) (initial (f' + n') (f' + b)) :
    Matrix (Fin (f + n)) (Fin (f' + n')) F →ₗ[F] Matrix (Fin (f + n)) (Fin (f' + n')) F)
  set V := Submodule.span F (Set.range fun t => stackRows Φ G * fam t * (stackRows Φ' G')ᵀ)
  set T := truncLin (F := F) (f := f) (f' := f') ha hb
  -- The truncation is injective on the box.
  have hinj : V.map B ⊓ LinearMap.ker T = ⊥ := by
    rw [eq_bot_iff]
    intro M hM
    obtain ⟨⟨M', -, rfl⟩, hk⟩ := Submodule.mem_inf.mp hM
    rw [LinearMap.mem_ker] at hk
    rw [Submodule.mem_bot]
    ext r c
    rw [boxProj_apply]
    split_ifs with hr hc
    · have h2 : B M' r c = 0 :=
        congrFun (congrFun hk ⟨r, by simpa [initial] using hr⟩) ⟨c, by simpa [initial] using hc⟩
      simpa [B, boxProj_apply, hr, hc] using h2
    · rfl
    · rfl
  have hsplit := finrank_map_add_finrank_inf_ker T (V.map B)
  rw [hinj, finrank_bot, add_zero] at hsplit
  rw [← hsplit, ← Submodule.map_comp, Submodule.map_span, ← Set.range_comp]
  refine congrArg (fun S : Fin q ⊕ Fin q → Matrix (Fin (f + a)) (Fin (f' + b)) F =>
    finrank F (Submodule.span F (Set.range S))) (funext fun t => ?_)
  simp only [Function.comp_apply, LinearMap.coe_comp]
  have hZ : ∀ v : Fin n → F, truncate (Nat.add_le_add_left ha f) (stackRows Φ G *ᵥ v) =
      stackRows Φ (G.submatrix (Fin.castLE ha) id) *ᵥ v := truncate_stackRows_mulVec ha Φ G
  have hZ' : ∀ v : Fin n' → F, truncate (Nat.add_le_add_left hb f') (stackRows Φ' G' *ᵥ v) =
      stackRows Φ' (G'.submatrix (Fin.castLE hb) id) *ᵥ v := truncate_stackRows_mulVec hb Φ' G'
  have hshift : ∀ v : Fin n → F, stackRows Φ (G.submatrix (Fin.castLE ha) id) *ᵥ (Lj *ᵥ v) =
      Fin.append 0 ((G.submatrix (Fin.castLE ha) id * Lj) *ᵥ v) := by
    intro v
    rw [stackRows_mulVec, Matrix.mulVec_mulVec, hΦL, Matrix.zero_mulVec, Matrix.mulVec_mulVec]
  have hshift' : ∀ v : Fin n' → F, stackRows Φ' (G'.submatrix (Fin.castLE hb) id) *ᵥ (Lk *ᵥ v) =
      Fin.append 0 ((G'.submatrix (Fin.castLE hb) id * Lk) *ᵥ v) := by
    intro v
    rw [stackRows_mulVec, Matrix.mulVec_mulVec, hΦL', Matrix.zero_mulVec, Matrix.mulVec_mulVec]
  rw [hfam t]
  rcases t with h | h
  · simp only [Sum.elim_inl, shiftGens]
    rw [mul_vecMulVec_mul_transpose, truncLin_boxProj_vecMulVec, hZ, hZ']
  · simp only [Sum.elim_inr, shiftGens, Matrix.mul_add, Matrix.add_mul, map_add]
    rw [mul_vecMulVec_mul_transpose, mul_vecMulVec_mul_transpose, truncLin_boxProj_vecMulVec,
      truncLin_boxProj_vecMulVec, hZ, hZ', hZ, hZ', hshift, hshift']

end Truncation

/-- The coordinates of the generic core factors of side `s` in two modes `j ≠ k` and of the
opposite side in the same two modes are algebraically independent over `ℚ`. -/
theorem algebraicIndependent_allCoords_explicit (s : Fin 2) {j k : Fin 3} (hjk : j ≠ k) :
    AlgebraicIndependent ℚ (allCoords (Explicit.genericParams.x s j)
      (Explicit.genericParams.x s k) (Explicit.genericParams.x (opp s) j)
      (Explicit.genericParams.x (opp s) k)) := by
  let g : Fin explicitShape.q × ((Fin (explicitShape.n j) ⊕ Fin (explicitShape.n k)) ⊕
      (Fin (explicitShape.n j) ⊕ Fin (explicitShape.n k))) → explicitShape.CoreVar
    | (h, Sum.inl (Sum.inl d)) => ⟨s, j, h, d⟩
    | (h, Sum.inl (Sum.inr d)) => ⟨s, k, h, d⟩
    | (h, Sum.inr (Sum.inl d)) => ⟨opp s, j, h, d⟩
    | (h, Sum.inr (Sum.inr d)) => ⟨opp s, k, h, d⟩
  have hs : s ≠ opp s := by fin_cases s <;> decide
  have hg : Function.Injective g := by
    rintro ⟨h, (d | d) | (d | d)⟩ ⟨h', (d' | d') | (d' | d')⟩ e <;>
      simp only [g, Sigma.mk.inj_iff, heq_eq_eq, true_and] at e
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl)
      | exact absurd e.1 hjk
      | exact absurd e.1 hjk.symm
      | exact absurd e.1 hs
      | exact absurd e.1 hs.symm
  have := Explicit.algebraicIndependent_genericParams.comp g hg
  convert this using 1
  funext c
  rcases c with ⟨h, (d | d) | (d | d)⟩ <;> rfl

section Instantiation

/-- The ordinary coordinates of a group of distinct indices in the first factor are algebraically
independent. -/
theorem algebraicIndependent_groupMatrix_left {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {q N M N' M' k : ℕ} (x : Fin q → Fin N → Ω)
    (y : Fin q → Fin M → Ω) (ξ : Fin q → Fin N' → Ω) (η : Fin q → Fin M' → Ω)
    (hind : AlgebraicIndependent K (allCoords x y ξ η)) (σ : Fin k → Fin q)
    (hσ : Function.Injective σ) :
    AlgebraicIndependent K fun c : Fin N × Fin k => groupMatrix x σ c.1 c.2 :=
  hind.comp (fun c : Fin N × Fin k => (σ c.2, Sum.inl (Sum.inl c.1))) (by
    rintro ⟨c, t⟩ ⟨c', t'⟩ h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    rw [h.2, hσ h.1])

/-- The ordinary coordinates of a group of distinct indices in the second factor are algebraically
independent. -/
theorem algebraicIndependent_groupMatrix_right {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {q N M N' M' k : ℕ} (x : Fin q → Fin N → Ω)
    (y : Fin q → Fin M → Ω) (ξ : Fin q → Fin N' → Ω) (η : Fin q → Fin M' → Ω)
    (hind : AlgebraicIndependent K (allCoords x y ξ η)) (σ : Fin k → Fin q)
    (hσ : Function.Injective σ) :
    AlgebraicIndependent K fun c : Fin M × Fin k => groupMatrix y σ c.1 c.2 :=
  hind.comp (fun c : Fin M × Fin k => (σ c.2, Sum.inl (Sum.inr c.1))) (by
    rintro ⟨c, t⟩ ⟨c', t'⟩ h
    simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
    rw [h.2, hσ h.1])

/-- A matrix whose rank is its number of columns has injective `mulVec`. -/
theorem mulVec_injective_of_le_rank {m n : ℕ} {F : Type*} [Field F] (P : Matrix (Fin m) (Fin n) F)
    (h : n ≤ P.rank) : Function.Injective P.mulVec := by
  have hli : LinearIndependent F P.col := by
    have : LinearIndependent F Pᵀ.row := by
      refine linearIndependent_row_of_le_rank Pᵀ ?_
      rw [Matrix.rank_transpose]
      exact h
    exact this
  exact Matrix.mulVec_injective_iff.mpr hli

/-- The stacked matrix `(A; B)` times `X` has injective `mulVec` if `B X` does. -/
theorem stackRows_mul_injective {F : Type*} [Field F] {f a N k : ℕ} (A : Matrix (Fin f) (Fin N) F)
    (B : Matrix (Fin a) (Fin N) F) (X : Matrix (Fin N) (Fin k) F)
    (h : Function.Injective (B * X).mulVec) : Function.Injective (stackRows A B * X).mulVec := by
  intro v w hvw
  apply h
  funext t
  have := congrFun hvw (Fin.natAdd f t)
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, stackRows] using this

local notation "𝔽" => Explicit.GenericField

/-- The joint bound `augmented` is a lower bound for the gain of the recurrence of restored
images. Let `L_i` be maps over the algebraic closure `𝔽` of `ℚ(z)` of ranks `p_i` and
coranks `f_i = n_i - p_i`. Let `Φ_i` be `f_i × n_i` matrices of full row rank with `Φ_i L_i = 0`
whose entries generate a field of transcendence degree at most `f_i p_i` over `ℚ`, and let `Γ_i`
be square matrices over `ℚ` whose first `p_i` rows times `L_i` have rank `p_i`. For two modes
`j ≠ k`, `a ≤ p_j` and `b ≤ p_k`, let `lower` be at most the pair rank of the vectors
`(Φ_j x_{jh}, Γ_j^{(a)} x_{jh})` and `(Φ_k x_{kh}, Γ_k^{(b)} x_{kh})`, where `Γ^{(a)}` keeps the
first `a` rows. With `full`, suppose `a = p_j` and `b = p_k`. Then `augmented` is at most
the dimension of the box projection of the span of the matrices `Z_j A Z_kᵀ` for the matrices `A`
of `imageFamily` (`imageGain`). -/
theorem augmented_le_imageGain (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i)) 𝔽)
    {f : Fin 3 → ℕ} (hf : ∀ i, f i = explicitShape.n i - (L i).rank)
    (Φ : (i : Fin 3) → Matrix (Fin (f i)) (Fin (explicitShape.n i)) 𝔽)
    (Γ : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i)) ℚ)
    (hΦ : ∀ i, f i ≤ (Φ i).rank) (hΦL : ∀ i, Φ i * L i = 0)
    (hΦ0 : ∀ i, Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range fun c : Fin (f i) × Fin (explicitShape.n i) => Φ i c.1 c.2)) ≤
        (f i * (explicitShape.n i - f i) : ℕ))
    (hΓ : ∀ i, (L i).rank ≤ (((Γ i).map (algebraMap ℚ 𝔽)).submatrix
      (Fin.castLE (L i).rank_le_height) id * L i).rank)
    {j k : Fin 3} (hjk : j ≠ k) {a b : ℕ} (ha : a ≤ (L j).rank) (hb : b ≤ (L k).rank)
    {lower : ℕ} {full : Bool}
    (hlower : lower ≤ pairRank
      (fun h => stackRows (Φ j) (((Γ j).map (algebraMap ℚ 𝔽)).submatrix
        (Fin.castLE (ha.trans (L j).rank_le_height)) id) *ᵥ Explicit.genericParams.x s j h)
      (fun h => stackRows (Φ k) (((Γ k).map (algebraMap ℚ 𝔽)).submatrix
        (Fin.castLE (hb.trans (L k).rank_le_height)) id) *ᵥ Explicit.genericParams.x s k h))
    (hfull : full = true → a = (L j).rank ∧ b = (L k).rank) :
    augmented (explicitShape.n j) (explicitShape.n k) (explicitShape.n j) (explicitShape.n k)
        (L j).rank (L k).rank a b lower full ≤
      finrank 𝔽 ((Submodule.span 𝔽 (Set.range fun t =>
        stackRows (Φ j) ((Γ j).map (algebraMap ℚ 𝔽)) * imageFamily (Explicit.genericParams.x s)
          (Explicit.genericParams.x (opp s)) L j k t *
            (stackRows (Φ k) ((Γ k).map (algebraMap ℚ 𝔽)))ᵀ)).map
        (boxProj (initial (f j + explicitShape.n j) (f j + a))
          (initial (f k + explicitShape.n k) (f k + b)))) := by
  classical
  set p := (L j).rank with hp
  set r := (L k).rank with hr
  have hpn : p ≤ explicitShape.n j := (L j).rank_le_height
  have hrm : r ≤ explicitShape.n k := (L k).rank_le_height
  have ha' : a ≤ explicitShape.n j := ha.trans hpn
  have hb' : b ≤ explicitShape.n k := hb.trans hrm
  set Gj := (Γ j).map (algebraMap ℚ 𝔽) with hGj
  set Gk := (Γ k).map (algebraMap ℚ 𝔽) with hGk
  set Gr := Gj.submatrix (Fin.castLE ha') id with hGr
  set Gr' := Gk.submatrix (Fin.castLE hb') id with hGr'
  set A := Gr * L j with hA
  set B := Gr' * L k with hB
  -- The gain is the dimension of the joint span.
  have hR₀ := finrank_boxProj_span_eq ha' hb' (Φ j) Gj (Φ k) Gk (L j) (L k) (hΦL j) (hΦL k)
    (Explicit.genericParams.x s j) (Explicit.genericParams.x s k)
    (Explicit.genericParams.x (opp s) j) (Explicit.genericParams.x (opp s) k)
    (imageFamily (Explicit.genericParams.x s) (Explicit.genericParams.x (opp s)) L j k)
    (fun t => by rcases t with h | h <;> rfl)
  rw [hR₀]
  have hind := algebraicIndependent_allCoords_explicit s hjk
  have hind₂ := algebraicIndependent_corePair s hjk
  generalize Explicit.genericParams.x s j = x at hind hind₂ hlower ⊢
  generalize Explicit.genericParams.x s k = x' at hind hind₂ hlower ⊢
  generalize Explicit.genericParams.x (opp s) j = y at hind ⊢
  generalize Explicit.genericParams.x (opp s) k = y' at hind ⊢
  set R₀ := finrank 𝔽 (Submodule.span 𝔽 (Set.range (shiftGens (stackRows (Φ j) Gr)
    (stackRows (Φ k) Gr') A B x x' y y'))) with hR₀def
  have hlowerR : lower ≤ R₀ := by
    refine hlower.trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_))
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl h, rfl⟩
  -- The chart field.
  set Kc := IntermediateField.adjoin ℚ
    (((Set.range fun c : Fin (f j) × Fin (explicitShape.n j) => Φ j c.1 c.2) ∪
      Set.range fun c : Fin (f k) × Fin (explicitShape.n k) => Φ k c.1 c.2) ∪
      ((Set.range fun c : Fin a × Fin (explicitShape.n j) => A c.1 c.2) ∪
        Set.range fun c : Fin b × Fin (explicitShape.n k) => B c.1 c.2)) with hKc
  have hfj : f j = explicitShape.n j - p := hf j
  have hfk : f k = explicitShape.n k - r := hf k
  have hKctr : Algebra.trdeg ℚ Kc ≤ ((if full = true then p * (explicitShape.n j +
      explicitShape.n j - p) + r * (explicitShape.n k + explicitShape.n k - r)
      else f j * p + a * explicitShape.n j + f k * r + b * explicitShape.n k : ℕ) : Cardinal) := by
    have hA' : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (Set.range fun c : Fin a × Fin (explicitShape.n j) => A c.1 c.2)) ≤
          ((a * explicitShape.n j : ℕ) : Cardinal) :=
      (trdeg_adjoin_le_cardinalMk _).trans ((cardinalMk_range_le_card _).trans (by simp))
    have hB' : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (Set.range fun c : Fin b × Fin (explicitShape.n k) => B c.1 c.2)) ≤
          ((b * explicitShape.n k : ℕ) : Cardinal) :=
      (trdeg_adjoin_le_cardinalMk _).trans ((cardinalMk_range_le_card _).trans (by simp))
    have h1 := (trdeg_adjoin_union_le (K := ℚ) _ _).trans (add_le_add
      ((trdeg_adjoin_union_le (K := ℚ) _ _).trans (add_le_add (hΦ0 j) (hΦ0 k)))
      ((trdeg_adjoin_union_le (K := ℚ) _ _).trans (add_le_add hA' hB')))
    have e1 : f j * (explicitShape.n j - f j) = f j * p := by rw [hfj, Nat.sub_sub_self hpn]
    have e2 : f k * (explicitShape.n k - f k) = f k * r := by rw [hfk, Nat.sub_sub_self hrm]
    have key : f j * (explicitShape.n j - f j) + f k * (explicitShape.n k - f k) +
        (a * explicitShape.n j + b * explicitShape.n k) ≤
        (if full = true then p * (explicitShape.n j + explicitShape.n j - p) +
          r * (explicitShape.n k + explicitShape.n k - r)
          else f j * p + a * explicitShape.n j + f k * r + b * explicitShape.n k) := by
      rw [e1, e2]
      cases full
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · obtain ⟨rfl, rfl⟩ := hfull rfl
        simp only [↓reduceIte]
        have e3 : p * (explicitShape.n j + explicitShape.n j - p) =
            f j * p + p * explicitShape.n j := by
          rw [hfj, show explicitShape.n j + explicitShape.n j - p = (explicitShape.n j - p) +
            explicitShape.n j by omega, Nat.mul_add, Nat.mul_comm]
        have e4 : r * (explicitShape.n k + explicitShape.n k - r) =
            f k * r + r * explicitShape.n k := by
          rw [hfk, show explicitShape.n k + explicitShape.n k - r = (explicitShape.n k - r) +
            explicitShape.n k by omega, Nat.mul_add, Nat.mul_comm]
        rw [e3, e4]
        omega
    calc _ ≤ _ := h1
      _ = ((f j * (explicitShape.n j - f j) + f k * (explicitShape.n k - f k) +
          (a * explicitShape.n j + b * explicitShape.n k) : ℕ) : Cardinal) := by push_cast; rfl
      _ ≤ _ := by exact_mod_cast key
  -- Entries in the chart field.
  have hΦjK : ∀ i c, Φ j i c ∈ Kc := fun i c =>
    IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inl ⟨(i, c), rfl⟩))
  have hΦkK : ∀ i c, Φ k i c ∈ Kc := fun i c =>
    IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inr ⟨(i, c), rfl⟩))
  have hAK : ∀ i c, A i c ∈ Kc := fun i c =>
    IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inl ⟨(i, c), rfl⟩))
  have hBK : ∀ i c, B i c ∈ Kc := fun i c =>
    IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inr ⟨(i, c), rfl⟩))
  have hGrK : ∀ i c, Gr i c ∈ Kc := fun i c => IntermediateField.algebraMap_mem Kc _
  have hGr'K : ∀ i c, Gr' i c ∈ Kc := fun i c => IntermediateField.algebraMap_mem Kc _
  have hAr : a ≤ A.rank := le_rank_submatrix_mul Gj (L j) hpn ha (hΓ j)
  have hBr : b ≤ B.rank := le_rank_submatrix_mul Gk (L k) hrm hb (hΓ k)
  have hGrr : a ≤ Gr.rank := hAr.trans (Matrix.rank_mul_le_left _ _)
  have hGr'r : b ≤ Gr'.rank := hBr.trans (Matrix.rank_mul_le_left _ _)
  -- Independence of the vectors of a group.
  have hXind : ∀ {k' : ℕ} (σ : Fin k' → Fin explicitShape.q), Function.Injective σ →
      AlgebraicIndependent ℚ (fun c : Fin (explicitShape.n j) × Fin k' => groupMatrix x σ c.1 c.2) :=
    fun σ hσ => algebraicIndependent_groupMatrix_left x x' y y' hind σ hσ
  have hYind : ∀ {k' : ℕ} (σ : Fin k' → Fin explicitShape.q), Function.Injective σ →
      AlgebraicIndependent ℚ (fun c : Fin (explicitShape.n k) × Fin k' => groupMatrix x' σ c.1 c.2) :=
    fun σ hσ => algebraicIndependent_groupMatrix_right x x' y y' hind σ hσ
  have hindep : ∀ k', k' ≤ (if full = true then min (min (explicitShape.n j)
      (explicitShape.n k)) 8 else min (min a b) 8) → ∀ σ : Fin k' → Fin explicitShape.q,
      Function.Injective σ →
      Function.Injective (stackRows (Φ j) Gr * groupMatrix x σ).mulVec ∧
      Function.Injective (stackRows (Φ k) Gr' * groupMatrix x' σ).mulVec := by
    intro k' hkmax σ hσ
    cases full
    · simp only [Bool.false_eq_true, ↓reduceIte] at hkmax
      set E := (⊥ : IntermediateField ℚ 𝔽)
      have hbot : ∀ z ∈ E, z ∈ Set.range (algebraMap ℚ 𝔽) := fun z hz =>
        IntermediateField.mem_bot.mp hz
      refine ⟨stackRows_mul_injective _ _ _ ?_, stackRows_mul_injective _ _ _ ?_⟩
      · refine mulVec_injective_of_algebraicIndependent (K := E) _ (by omega) ?_
        exact algebraicIndependent_mul E Gr (fun i c => IntermediateField.algebraMap_mem E _) hGrr
          _ (algebraicIndependent_of_le_range E hbot (hXind σ hσ))
      · refine mulVec_injective_of_algebraicIndependent (K := E) _ (by omega) ?_
        exact algebraicIndependent_mul E Gr' (fun i c => IntermediateField.algebraMap_mem E _)
          hGr'r _ (algebraicIndependent_of_le_range E hbot (hYind σ hσ))
    · obtain ⟨rfl, rfl⟩ := hfull rfl
      simp only [↓reduceIte] at hkmax
      have hP : explicitShape.n j ≤ (stackRows (Φ j) Gr).rank := by
        have := le_rank_stackRows_submatrix (Φ j) Gj (L j) hpn le_rfl (hΦ j) (hΦL j) (hΓ j)
        have h2 : f j + p = explicitShape.n j := by omega
        exact h2.symm.le.trans this
      have hQ : explicitShape.n k ≤ (stackRows (Φ k) Gr').rank := by
        have := le_rank_stackRows_submatrix (Φ k) Gk (L k) hrm le_rfl (hΦ k) (hΦL k) (hΓ k)
        have h2 : f k + r = explicitShape.n k := by omega
        exact h2.symm.le.trans this
      have hX := mulVec_injective_of_algebraicIndependent _ (by omega) (hXind σ hσ)
      have hY := mulVec_injective_of_algebraicIndependent _ (by omega) (hYind σ hσ)
      refine ⟨fun v w h => hX (mulVec_injective_of_le_rank _ hP ?_),
        fun v w h => hY (mulVec_injective_of_le_rank _ hQ ?_)⟩
      · simpa only [Matrix.mulVec_mulVec] using h
      · simpa only [Matrix.mulVec_mulVec] using h
  -- The quotient bounds of the groups.
  have := finTrdeg_genericField
  have hρ : ∀ k', k' ≤ (if full = true then min (min (explicitShape.n j)
      (explicitShape.n k)) 8 else min (min a b) 8) → ∀ σ : Fin k' → Fin explicitShape.q,
      Function.Injective σ → ∃ (m₁ m₂ : ℕ)
      (Ak : Matrix (Fin m₁) (Fin (f j + a)) 𝔽) (Bk : Matrix (Fin m₂) (Fin (f k + b)) 𝔽),
      (∀ t, Ak *ᵥ (stackRows (Φ j) Gr *ᵥ x (σ t)) = 0) ∧
      (∀ t, Bk *ᵥ (stackRows (Φ k) Gr' *ᵥ x' (σ t)) = 0) ∧
      ordinary (q - k') (explicitShape.n j - k') (explicitShape.n k - k') (f j + a - k')
          (f k + b - k') (f j * (p - a) + f k * (r - b)) ≤
        pairRank (fun h => Ak *ᵥ (stackRows (Φ j) Gr *ᵥ x h))
          (fun h => Bk *ᵥ (stackRows (Φ k) Gr' *ᵥ x' h)) := by
    intro k' hkmax σ hσ
    obtain ⟨MP, hMPu, hP₀r, hP₀Δ⟩ := exists_chart (K := ℚ) (Φ j)
      ((Γ j).submatrix (Fin.castLE ha') id)
      (le_rank_stackRows_submatrix (Φ j) Gj (L j) hpn ha (hΦ j) (hΦL j) (hΓ j))
    obtain ⟨MQ, hMQu, hQ₀r, hQ₀Δ⟩ := exists_chart (K := ℚ) (Φ k)
      ((Γ k).submatrix (Fin.castLE hb') id)
      (le_rank_stackRows_submatrix (Φ k) Gk (L k) hrm hb (hΦ k) (hΦL k) (hΓ k))
    have e1 : explicitShape.n j - (f j + a) = p - a := by rw [hfj]; omega
    have e2 : explicitShape.n k - (f k + b) = r - b := by rw [hfk]; omega
    rw [e1] at hP₀Δ
    rw [e2] at hQ₀Δ
    have hΔ := (trdeg_adjoin_union_le (K := ℚ) _ _).trans (add_le_add hP₀Δ hQ₀Δ)
    rw [← Nat.cast_add] at hΔ
    obtain ⟨hV, hW⟩ := hindep k' hkmax σ hσ
    have hV₀ : Function.Injective ((MP * stackRows (Φ j) Gr) * groupMatrix x σ).mulVec := by
      intro v w h
      apply hV
      apply Matrix.mulVec_injective_of_isUnit hMPu
      simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using h
    have hW₀ : Function.Injective ((MQ * stackRows (Φ k) Gr') * groupMatrix x' σ).mulVec := by
      intro v w h
      apply hW
      apply Matrix.mulVec_injective_of_isUnit hMQu
      simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using h
    obtain ⟨Ak₀, Bk₀, hk1, hk2, hle⟩ := quotient_le_pairRank (K := ℚ) x x'
      hind₂ _ _ hP₀r hQ₀r _ hΔ σ hσ hV₀ hW₀
    refine ⟨_, _, Ak₀ * MP, Bk₀ * MQ, fun t => ?_, fun t => ?_, ?_⟩
    · have := hk1 t
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc] at this ⊢
      exact this
    · have := hk2 t
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc] at this ⊢
      exact this
    · refine hle.trans (le_of_eq ?_)
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rfl
  have hsMax : pairRank (fun h => stackRows (Φ j) Gr *ᵥ x h)
      (fun h => stackRows (Φ k) Gr' *ᵥ x' h) ≤ min q ((f j + a) * (f k + b)) :=
    le_min (pairRank_le_card _ _) (pairRank_le_mul _ _)
  have hn12 : 12 ≤ explicitShape.n j ∧ 12 ≤ explicitShape.n k := by
    constructor <;> [fin_cases j; fin_cases k] <;> decide
  refine augmented_le hlowerR (fun hdeg => ?_) (fun k' hk2 hkmax => ?_)
  · rw [← hf j, ← hf k]
    have h1 : 1 ≤ (if full = true then min (min (explicitShape.n j) (explicitShape.n k)) 8
        else min (min a b) 8) := by
      cases full
      · simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, beq_iff_eq] at hdeg
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [↓reduceIte]
        omega
    have key := individual_count Kc hKctr x x' y y' hind (Φ j) Gr (Φ k) Gr' A B hΦjK hGrK hΦkK
      hGr'K hAK hBK (hΦ j) (hΦ k) hAr hBr hlower hsMax
      (decide (2 ≤ (if full = true then min (min (explicitShape.n j) (explicitShape.n k)) 8
        else min (min a b) 8))) (hindep 1 h1) (hρ 1 h1)
      (fun ht => hindep 2 (of_decide_eq_true ht)) (fun ht => hρ 2 (of_decide_eq_true ht))
    simp only [decide_eq_true_eq] at key
    exact key
  · rw [← hf j, ← hf k]
    exact groups_count Kc hKctr x x' y y' hind (Φ j) Gr (Φ k) Gr' A B hΦjK hGrK hΦkK hGr'K hAK
      hBK (hΦ j) (hΦ k) hAr hBr hlower (hindep k' hkmax) (hρ k' hkmax)

end Instantiation

end OpenTanuki.Additivity.ExplicitPair.StripBound
