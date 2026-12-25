import OpenTanuki.Additivity.ExplicitPair.StripBounds.AugmentedCount

/-!
# Strip bounds: the individual count of the joint span

In the setting of `StripBounds/AugmentedCount.lean`, let `v_h = P x_h` and `w_h = Q y_h`, let `L`
be the joint span of the pair products `v_h w_hᵀ` and of the shifted sums
`(0, A ξ_h) w_hᵀ + v_h (0, B η_h)ᵀ`, let `S` be the span of the pair products, `R₀ = dim L` and
`s = dim S`. The *tangent span* `U_h` of `v_h w_hᵀ` is the space of the matrices
`e w_hᵀ + v_h e'ᵀ` (`tangentLin`). This module proves the individual bound of the joint span
(`individual_count`): with `λ = q + lower - R₀`, `D₁ = a + b + 1 + ρ₁ - [f = 0] - [g = 0]` and an
improvement `γ`,

`[λ > 0] (D₁ - R₀) + (λ - 1) (D₁ + γ - R₀) ≤ C₀`.

Here `ρ₁` and `ρ₂` bound the pair ranks after the quotients by the factors of one and of two
indices, `γ = ⌊(R₀ + ρ₂ + 1 - 2 s_max) / 2⌋` when quotients by two indices are available and
`γ = 0` otherwise, and `s_max ≥ s`.

* One index (`single_le_finrank`). The shifted products `T_h` of one index satisfy
  `a + b + ρ₁ + [α = β = 0] + R₀ ≤ dim (T_h + L) + Ω_h + α β`, where `Ω_h = dim (L ∩ (S + U_h))`
  and `α`, `β` detect whether `x_h` and `y_h` lie in the images. When neither does, the pair
  product `v_h w_hᵀ` lies in `S ∩ U_h` but not in `T_h`, since its block in the first `f` rows
  and `g` columns does not vanish.
* Two indices (`pair_le_finrank`). For distinct indices with independent vectors the tangent
  spans meet in dimension at most two (`finrank_range_inf_range_tangentLin_le`), and
  `Ω_h + Ω_l + ρ₂ ≤ R₀ + 2 s`. Hence all but at most one index have
  `Ω_h ≤ s + ⌊(R₀ - ρ₂) / 2⌋`.
* The count (`individual_count`). Each index outside a basis of `L` modulo `S` costs at least
  `D₁ - Ω_h` degrees of freedom of the opposite and ordinary coordinates, the memberships costing
  `f` and `g` (`chain_count` with groups of one index), and `le_sum_of_all_but_one` adds the
  costs.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki

section Tangent

variable {Ω : Type*} [Field Ω]

/-- The tangent span of a pair product `v wᵀ`: the matrices `e wᵀ + v e'ᵀ`. -/
def tangentLin {m n : ℕ} (v : Fin m → Ω) (w : Fin n → Ω) :
    ((Fin m → Ω) × (Fin n → Ω)) →ₗ[Ω] Matrix (Fin m) (Fin n) Ω where
  toFun e := vecMulVec e.1 w + vecMulVec v e.2
  map_add' e e' := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_vecMulVec, Matrix.vecMulVec_add]
    abel
  map_smul' c e := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
      RingHom.id_apply, smul_add]

/-- The value of `tangentLin`. -/
theorem tangentLin_apply {m n : ℕ} (v : Fin m → Ω) (w : Fin n → Ω) (e : (Fin m → Ω) × (Fin n → Ω)) :
    tangentLin v w e = vecMulVec e.1 w + vecMulVec v e.2 := rfl

/-- The products `e wᵀ` lie in the tangent span of `v wᵀ`. -/
theorem vecMulVec_left_mem_range {m n : ℕ} (v : Fin m → Ω) (w : Fin n → Ω) (e : Fin m → Ω) :
    vecMulVec e w ∈ LinearMap.range (tangentLin v w) :=
  ⟨(e, 0), by simp [tangentLin_apply]⟩

/-- The products `v eᵀ` lie in the tangent span of `v wᵀ`. -/
theorem vecMulVec_right_mem_range {m n : ℕ} (v : Fin m → Ω) (w : Fin n → Ω) (e : Fin n → Ω) :
    vecMulVec v e ∈ LinearMap.range (tangentLin v w) :=
  ⟨(0, e), by simp [tangentLin_apply]⟩

/-- Two tangent spans of independent pairs meet in dimension at most two. Let `v, v'` be
independent vectors and `w, w'` independent vectors. Every matrix `e wᵀ + v e'ᵀ` that is also of
the form `ε w'ᵀ + v' ε'ᵀ` lies in the span of `v' wᵀ` and `v w'ᵀ`. -/
theorem range_inf_range_tangentLin_le {m n : ℕ} (v v' : Fin m → Ω) (w w' : Fin n → Ω)
    (hV : Function.Injective (Matrix.of fun i (r : Fin 2) => ![v, v'] r i).mulVec)
    (hW : Function.Injective (Matrix.of fun j (r : Fin 2) => ![w, w'] r j).mulVec) :
    LinearMap.range (tangentLin v w) ⊓ LinearMap.range (tangentLin v' w') ≤
      Submodule.span Ω {vecMulVec v' w, vecMulVec v w'} := by
  classical
  intro M hMM
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hMM
  obtain ⟨⟨e, e'⟩, rfl⟩ := h1
  obtain ⟨⟨ε, ε'⟩, hM⟩ := h2
  set V := Matrix.of fun i (r : Fin 2) => ![v, v'] r i
  set W := Matrix.of fun j (r : Fin 2) => ![w, w'] r j
  obtain ⟨V', hV'⟩ := exists_leftInverse_matrix V hV
  obtain ⟨W', hW'⟩ := exists_leftInverse_matrix W hW
  set U := Matrix.of fun i (r : Fin 2) => ![e, -ε] r i
  set T := Matrix.of fun j (r : Fin 2) => ![e', -ε'] r j
  have hM' : ∀ i j, ε i * w' j + v' i * ε' j = e i * w j + v i * e' j := fun i j => by
    have := congrFun (congrFun hM i) j
    simpa [tangentLin_apply, vecMulVec_apply] using this
  have hsum : U * Wᵀ + V * Tᵀ = 0 := by
    ext i j
    simp [U, W, V, T, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(hM' i j))
  -- `U = V Θ` and `Tᵀ = - Θ Wᵀ` with `Θ = V' U`.
  have e1 : U * Wᵀ = -(V * Tᵀ) := eq_neg_of_add_eq_zero_left hsum
  have hU : U = V * (V' * U) := by
    have h2 : U = -(V * (Tᵀ * W'ᵀ)) := by
      have : U = U * Wᵀ * W'ᵀ := by
        rw [Matrix.mul_assoc, ← Matrix.transpose_mul, hW', Matrix.transpose_one, Matrix.mul_one]
      rw [this, e1, Matrix.neg_mul, Matrix.mul_assoc]
    rw [h2, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc V' V, hV', Matrix.one_mul]
  have hT : Tᵀ = -((V' * U) * Wᵀ) := by
    have e2 : V * Tᵀ = -(U * Wᵀ) := eq_neg_of_add_eq_zero_right hsum
    calc Tᵀ = V' * (V * Tᵀ) := by rw [← Matrix.mul_assoc, hV', Matrix.one_mul]
      _ = -((V' * U) * Wᵀ) := by rw [e2, Matrix.mul_neg, Matrix.mul_assoc]
  set Θ := V' * U
  have he : e = Θ 0 0 • v + Θ 1 0 • v' := by
    funext i
    have := congrFun (congrFun hU i) 0
    simp only [U, Matrix.of_apply, Matrix.cons_val_zero] at this
    rw [this, Matrix.mul_apply, Fin.sum_univ_two]
    simp [V, mul_comm]
  have he' : e' = -(Θ 0 0 • w + Θ 0 1 • w') := by
    funext j
    have := congrFun (congrFun hT 0) j
    simp only [T, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.neg_apply] at this
    rw [this, Matrix.mul_apply, Fin.sum_univ_two]
    simp [W, mul_comm]
  have hval : vecMulVec e w + vecMulVec v e' = Θ 1 0 • vecMulVec v' w + (-Θ 0 1) • vecMulVec v w' := by
    rw [he, he']
    ext i j
    simp only [vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rw [tangentLin_apply]
  show vecMulVec e w + vecMulVec v e' ∈ _
  rw [hval]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))

/-- Two tangent spans of independent pairs meet in dimension at most two. -/
theorem finrank_range_inf_range_tangentLin_le {m n : ℕ} (v v' : Fin m → Ω) (w w' : Fin n → Ω)
    (hV : Function.Injective (Matrix.of fun i (r : Fin 2) => ![v, v'] r i).mulVec)
    (hW : Function.Injective (Matrix.of fun j (r : Fin 2) => ![w, w'] r j).mulVec) :
    finrank Ω ↥(LinearMap.range (tangentLin v w) ⊓ LinearMap.range (tangentLin v' w')) ≤ 2 := by
  classical
  refine (Submodule.finrank_mono (range_inf_range_tangentLin_le v v' w w' hV hW)).trans ?_
  have h := finrank_span_finset_le_card (R := Ω)
    ({vecMulVec v' w, vecMulVec v w'} : Finset (Matrix (Fin m) (Fin n) Ω))
  rw [Finset.coe_insert, Finset.coe_singleton] at h
  exact h.trans Finset.card_le_two

end Tangent

section Single

variable {Ω : Type*} [Field Ω]

/-- The block of the first `f` rows and first `g` columns. -/
def topLeftLin (f a g b : ℕ) :
    Matrix (Fin (f + a)) (Fin (g + b)) Ω →ₗ[Ω] Matrix (Fin f) (Fin g) Ω where
  toFun M := M.submatrix (Fin.castAdd a) (Fin.castAdd b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The product of two nonzero vectors is a nonzero matrix. -/
theorem vecMulVec_ne_zero {m n : ℕ} {v : Fin m → Ω} {w : Fin n → Ω} (hv : v ≠ 0) (hw : w ≠ 0) :
    vecMulVec v w ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  intro h
  have := congrFun (congrFun h i) j
  simp only [vecMulVec_apply, Matrix.zero_apply] at this
  exact (mul_ne_zero hi hj) this

/-- A column of a matrix with injective `mulVec` is not zero. -/
theorem col_ne_zero_of_injective {m k : ℕ} (V : Matrix (Fin m) (Fin k) Ω)
    (hV : Function.Injective V.mulVec) (r : Fin k) : (fun i => V i r) ≠ 0 := by
  classical
  intro h0
  have h1 : V *ᵥ Pi.single r 1 = V *ᵥ 0 := by
    rw [Matrix.mulVec_single_one, Matrix.mulVec_zero]
    exact h0
  have := congrFun (hV h1) r
  simp at this

/-- The span of the shifted products of a group of `k` indices with independent vectors has
dimension at least `k a + k b - (k - ρ_x)(k - ρ_y)`, where `ρ_x` and `ρ_y` are the ranks of
`Φ X_σ` and `Φ' Y_σ`. -/
theorem le_finrank_groupPsi {q N M N' M' f a g b k : ℕ} (Φ : Matrix (Fin f) (Fin N) Ω)
    (Gr : Matrix (Fin a) (Fin N) Ω) (Φ' : Matrix (Fin g) (Fin M) Ω)
    (Gr' : Matrix (Fin b) (Fin M) Ω) (A : Matrix (Fin a) (Fin N') Ω)
    (B : Matrix (Fin b) (Fin M') Ω) (hAr : a ≤ A.rank) (hBr : b ≤ B.rank)
    (x : Fin q → Fin N → Ω) (y : Fin q → Fin M → Ω) (σ : Fin k → Fin q)
    (hV : Function.Injective (stackRows Φ Gr * groupMatrix x σ).mulVec)
    (hW : Function.Injective (stackRows Φ' Gr' * groupMatrix y σ).mulVec) :
    k * a + k * b ≤ finrank Ω (Submodule.span Ω (Set.range
        (groupPsi (stackRows Φ Gr) (stackRows Φ' Gr') A B x y σ))) +
      (k - (Φ * groupMatrix x σ).rank) * (k - (Φ' * groupMatrix y σ).rank) := by
  classical
  set P := stackRows Φ Gr
  set Q := stackRows Φ' Gr'
  set T := Submodule.span Ω (Set.range (groupPsi P Q A B x y σ))
  have hAs : Function.Surjective A.mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    exact le_antisymm A.rank_le_height hAr
  have hBs : Function.Surjective B.mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    exact le_antisymm B.rank_le_height hBr
  have h1 := le_finrank_add_of_shifted (P * groupMatrix x σ) (Q * groupMatrix y σ) hV hW T
    (fun r u => by
      obtain ⟨ξ', rfl⟩ := hAs u
      have e : (fun j => (Q * groupMatrix y σ) j r) = Q *ᵥ y (σ r) := by
        rw [mul_groupMatrix]
        rfl
      rw [e, ← sum_smul_vecMulVec_append_left]
      exact sum_mem fun c _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(r, Sum.inl c), rfl⟩))
    (fun r t => by
      obtain ⟨η', rfl⟩ := hBs t
      have e : (fun i => (P * groupMatrix x σ) i r) = P *ᵥ x (σ r) := by
        rw [mul_groupMatrix]
        rfl
      rw [e, ← sum_smul_vecMulVec_append_right]
      exact sum_mem fun c _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(r, Sum.inr c), rfl⟩))
  rwa [stackRows_mul_submatrix, stackRows_mul_submatrix] at h1

/-- The count of a single index. Let `v_h = P x_h` and `w_h = Q y_h` with `P = (Φ; Gr)` and
`Q = (Φ'; Gr')`, and let `A` and `B` have full row ranks `a` and `b`. Suppose that `v_h` and
`w_h` are nonzero and that matrices `A₁` and `B₁` kill them and leave a pair rank at least `ρ₁`.
Let `T` be the span of the shifted products `(0, A e_c) w_hᵀ` and `v_h (0, B e_c)ᵀ`, `L` the joint
span, `S` the pair span and `U` the tangent span of `v_h w_hᵀ`. Let `α` and `β` be `1` minus the
ranks of `Φ x_h` and `Φ' y_h`, viewed as one-column matrices. Then
`a + b + ρ₁ + [α = β = 0] + dim L ≤ dim (T + L) + dim (L ∩ (S + U)) + α β`. -/
theorem single_le_finrank {q N M N' M' f a g b m m' ρ : ℕ} (Φ : Matrix (Fin f) (Fin N) Ω)
    (Gr : Matrix (Fin a) (Fin N) Ω) (Φ' : Matrix (Fin g) (Fin M) Ω)
    (Gr' : Matrix (Fin b) (Fin M) Ω) (A : Matrix (Fin a) (Fin N') Ω)
    (B : Matrix (Fin b) (Fin M') Ω) (hAr : a ≤ A.rank) (hBr : b ≤ B.rank)
    (x : Fin q → Fin N → Ω) (y : Fin q → Fin M → Ω) (ξ : Fin q → Fin N' → Ω)
    (η : Fin q → Fin M' → Ω) (h : Fin q)
    (hV : Function.Injective (stackRows Φ Gr * groupMatrix x (fun _ : Fin 1 => h)).mulVec)
    (hW : Function.Injective (stackRows Φ' Gr' * groupMatrix y (fun _ : Fin 1 => h)).mulVec)
    (Ak : Matrix (Fin m) (Fin (f + a)) Ω) (Bk : Matrix (Fin m') (Fin (g + b)) Ω)
    (hAk : Ak *ᵥ (stackRows Φ Gr *ᵥ x h) = 0) (hBk : Bk *ᵥ (stackRows Φ' Gr' *ᵥ y h) = 0)
    (hρ : ρ ≤ pairRank (fun h => Ak *ᵥ (stackRows Φ Gr *ᵥ x h))
      (fun h => Bk *ᵥ (stackRows Φ' Gr' *ᵥ y h))) :
    a + b + ρ + (if (Φ * groupMatrix x (fun _ : Fin 1 => h)).rank = 1 ∧
        (Φ' * groupMatrix y (fun _ : Fin 1 => h)).rank = 1 then 1 else 0) +
      finrank Ω (Submodule.span Ω (Set.range
        (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η))) ≤
    finrank Ω ↥(Submodule.span Ω (Set.range
          (groupPsi (stackRows Φ Gr) (stackRows Φ' Gr') A B x y (fun _ : Fin 1 => h))) ⊔
        Submodule.span Ω (Set.range (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η))) +
      finrank Ω ↥(Submodule.span Ω (Set.range
          (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η)) ⊓
        (pairSpan (fun h => stackRows Φ Gr *ᵥ x h) (fun h => stackRows Φ' Gr' *ᵥ y h) ⊔
          LinearMap.range (tangentLin (stackRows Φ Gr *ᵥ x h) (stackRows Φ' Gr' *ᵥ y h)))) +
      (1 - (Φ * groupMatrix x (fun _ : Fin 1 => h)).rank) *
        (1 - (Φ' * groupMatrix y (fun _ : Fin 1 => h)).rank) := by
  classical
  set σ : Fin 1 → Fin q := fun _ => h
  set P := stackRows Φ Gr
  set Q := stackRows Φ' Gr'
  set v := P *ᵥ x h
  set w := Q *ᵥ y h
  set T := Submodule.span Ω (Set.range (groupPsi P Q A B x y σ))
  set Lsp := Submodule.span Ω (Set.range (shiftGens P Q A B x y ξ η))
  set S := pairSpan (fun h => P *ᵥ x h) (fun h => Q *ᵥ y h)
  set U := LinearMap.range (tangentLin v w)
  have hSL : S ≤ Lsp := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl h, rfl⟩
  -- The count of the shifted products.
  have h1 : 1 * a + 1 * b ≤ finrank Ω T + (1 - (Φ * groupMatrix x σ).rank) *
      (1 - (Φ' * groupMatrix y σ).rank) := le_finrank_groupPsi Φ Gr Φ' Gr' A B hAr hBr x y σ hV hW
  have hTU : T ≤ U := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨r, c | c⟩, rfl⟩
    · exact vecMulVec_left_mem_range v w _
    · exact vecMulVec_right_mem_range v w _
  set π := sandwich Ak Bk
  have hUker : U ≤ LinearMap.ker π := by
    rintro _ ⟨e, rfl⟩
    rw [LinearMap.mem_ker, tangentLin_apply, map_add, sandwich_vecMulVec, sandwich_vecMulVec, hAk, hBk]
    ext i j
    simp
  have hsplit := finrank_map_add_finrank_inf_ker π S
  have hmap : S.map π = pairSpan (fun h => Ak *ᵥ (P *ᵥ x h)) (fun h => Bk *ᵥ (Q *ᵥ y h)) :=
    (pairSpan_mulVec Ak Bk _ _).symm
  have h4 : ρ ≤ finrank Ω (S.map π) := by rw [hmap]; exact hρ
  -- The refined bound on `T ∩ S`.
  have h2 : finrank Ω ↥(T ⊓ S) + (if (Φ * groupMatrix x σ).rank = 1 ∧
      (Φ' * groupMatrix y σ).rank = 1 then 1 else 0) ≤ finrank Ω ↥(S ⊓ LinearMap.ker π) := by
    have hle : T ⊓ S ≤ S ⊓ LinearMap.ker π := le_inf inf_le_right (inf_le_left.trans (hTU.trans hUker))
    split_ifs with hboth
    · have hlt : T ⊓ S < S ⊓ LinearMap.ker π := by
        refine lt_of_le_of_ne hle fun heq => ?_
        have hv0 : Φ *ᵥ x h ≠ 0 := by
          intro h0
          have : Φ * groupMatrix x σ = 0 := by
            ext i r
            have := congrFun h0 i
            simpa [groupMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, σ] using this
          rw [this, Matrix.rank_zero] at hboth
          exact absurd hboth.1 (by norm_num)
        have hw0 : Φ' *ᵥ y h ≠ 0 := by
          intro h0
          have : Φ' * groupMatrix y σ = 0 := by
            ext i r
            have := congrFun h0 i
            simpa [groupMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, σ] using this
          rw [this, Matrix.rank_zero] at hboth
          exact absurd hboth.2 (by norm_num)
        have hoS : vecMulVec v w ∈ S ⊓ LinearMap.ker π := by
          refine ⟨Submodule.subset_span ⟨h, rfl⟩, hUker ?_⟩
          exact ⟨(v, 0), by simp [tangentLin_apply]⟩
        rw [← heq] at hoS
        have hTtop : T ≤ LinearMap.ker (topLeftLin f a g b) := by
          rw [Submodule.span_le]
          rintro _ ⟨⟨r, c | c⟩, rfl⟩
          · ext i j
            show vecMulVec _ _ (Fin.castAdd a i) (Fin.castAdd b j) = 0
            simp [vecMulVec_apply]
          · ext i j
            show vecMulVec _ _ (Fin.castAdd a i) (Fin.castAdd b j) = 0
            simp [vecMulVec_apply]
        have := hTtop hoS.1
        rw [LinearMap.mem_ker] at this
        have htl : topLeftLin f a g b (vecMulVec v w) = vecMulVec (Φ *ᵥ x h) (Φ' *ᵥ y h) := by
          ext i j
          show vecMulVec v w (Fin.castAdd a i) (Fin.castAdd b j) = _
          simp only [v, w, P, Q, stackRows_mulVec, vecMulVec_apply, Fin.append_left]
        rw [htl] at this
        exact vecMulVec_ne_zero hv0 hw0 this
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    · simpa using Submodule.finrank_mono hle
  -- The bound on `T ∩ L`.
  have h3 : finrank Ω ↥(T ⊓ Lsp) + finrank Ω S ≤ finrank Ω ↥(T ⊓ S) +
      finrank Ω ↥(Lsp ⊓ (S ⊔ U)) := by
    have e1 := Submodule.finrank_sup_add_finrank_inf_eq (T ⊓ Lsp) S
    have e2 : T ⊓ Lsp ⊓ S = T ⊓ S := by
      rw [inf_assoc, inf_eq_right.mpr hSL]
    have e3 : finrank Ω ↥(T ⊓ Lsp ⊔ S) ≤ finrank Ω ↥(Lsp ⊓ (S ⊔ U)) :=
      Submodule.finrank_mono (sup_le (le_inf inf_le_right (inf_le_left.trans
        (hTU.trans le_sup_right))) (le_inf hSL le_sup_left))
    rw [e2] at e1
    omega
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq T Lsp
  have h6 : finrank Ω ↥(T ⊓ S) ≤ finrank Ω T := Submodule.finrank_mono inf_le_left
  simp only [Nat.one_mul] at h1
  generalize (1 - (Φ * groupMatrix x σ).rank) * (1 - (Φ' * groupMatrix y σ).rank) = αβ at h1 ⊢
  omega

end Single


section Pair

variable {Ω : Type*} [Field Ω]

/-- The joint span meets the tangent spans of two indices in little. Let `v_h = P x_h`,
`w_h = Q y_h`, let the vectors `v_h, v_l` be independent and the vectors `w_h, w_l` independent,
and let matrices `A₂` and `B₂` kill them and leave a pair rank at least `ρ₂`. With `Ω_h` the
dimension of `L ∩ (S + U_h)`, for the joint span `L`, the pair span `S` and the tangent span `U_h`
of `v_h w_hᵀ`, this gives `Ω_h + Ω_l + ρ₂ ≤ dim L + 2 dim S`. -/
theorem pair_le_finrank {q N M N' M' f a g b m m' ρ : ℕ} (Φ : Matrix (Fin f) (Fin N) Ω)
    (Gr : Matrix (Fin a) (Fin N) Ω) (Φ' : Matrix (Fin g) (Fin M) Ω)
    (Gr' : Matrix (Fin b) (Fin M) Ω) (A : Matrix (Fin a) (Fin N') Ω)
    (B : Matrix (Fin b) (Fin M') Ω) (x : Fin q → Fin N → Ω) (y : Fin q → Fin M → Ω)
    (ξ : Fin q → Fin N' → Ω) (η : Fin q → Fin M' → Ω) (h l : Fin q)
    (hV : Function.Injective (stackRows Φ Gr * groupMatrix x ![h, l]).mulVec)
    (hW : Function.Injective (stackRows Φ' Gr' * groupMatrix y ![h, l]).mulVec)
    (Ak : Matrix (Fin m) (Fin (f + a)) Ω) (Bk : Matrix (Fin m') (Fin (g + b)) Ω)
    (hAk : ∀ r, Ak *ᵥ (stackRows Φ Gr *ᵥ x (![h, l] r)) = 0)
    (hBk : ∀ r, Bk *ᵥ (stackRows Φ' Gr' *ᵥ y (![h, l] r)) = 0)
    (hρ : ρ ≤ pairRank (fun h => Ak *ᵥ (stackRows Φ Gr *ᵥ x h))
      (fun h => Bk *ᵥ (stackRows Φ' Gr' *ᵥ y h))) :
    finrank Ω ↥(Submodule.span Ω (Set.range
          (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η)) ⊓
        (pairSpan (fun h => stackRows Φ Gr *ᵥ x h) (fun h => stackRows Φ' Gr' *ᵥ y h) ⊔
          LinearMap.range (tangentLin (stackRows Φ Gr *ᵥ x h) (stackRows Φ' Gr' *ᵥ y h)))) +
      finrank Ω ↥(Submodule.span Ω (Set.range
          (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η)) ⊓
        (pairSpan (fun h => stackRows Φ Gr *ᵥ x h) (fun h => stackRows Φ' Gr' *ᵥ y h) ⊔
          LinearMap.range (tangentLin (stackRows Φ Gr *ᵥ x l) (stackRows Φ' Gr' *ᵥ y l)))) + ρ ≤
    finrank Ω (Submodule.span Ω (Set.range
        (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η))) +
      2 * finrank Ω (pairSpan (fun h => stackRows Φ Gr *ᵥ x h)
        (fun h => stackRows Φ' Gr' *ᵥ y h)) := by
  classical
  set P := stackRows Φ Gr
  set Q := stackRows Φ' Gr'
  set Lsp := Submodule.span Ω (Set.range (shiftGens P Q A B x y ξ η))
  set S := pairSpan (fun h => P *ᵥ x h) (fun h => Q *ᵥ y h)
  set Uh := LinearMap.range (tangentLin (P *ᵥ x h) (Q *ᵥ y h))
  set Ul := LinearMap.range (tangentLin (P *ᵥ x l) (Q *ᵥ y l))
  have hVm : (Matrix.of fun i (r : Fin 2) => ![P *ᵥ x h, P *ᵥ x l] r i) =
      P * groupMatrix x ![h, l] := by
    rw [mul_groupMatrix]
    ext i r
    fin_cases r <;> rfl
  have hWm : (Matrix.of fun j (r : Fin 2) => ![Q *ᵥ y h, Q *ᵥ y l] r j) =
      Q * groupMatrix y ![h, l] := by
    rw [mul_groupMatrix]
    ext i r
    fin_cases r <;> rfl
  -- The two tangent spans meet in dimension at most two.
  have hUU : finrank Ω ↥(Uh ⊓ Ul) ≤ 2 :=
    finrank_range_inf_range_tangentLin_le _ _ _ _ (hVm ▸ hV) (hWm ▸ hW)
  -- Each tangent span meets the pair span.
  have hvh : P *ᵥ x h ≠ 0 := by
    have := col_ne_zero_of_injective _ hV 0
    rwa [mul_groupMatrix] at this
  have hvl : P *ᵥ x l ≠ 0 := by
    have := col_ne_zero_of_injective _ hV 1
    rwa [mul_groupMatrix] at this
  have hwh : Q *ᵥ y h ≠ 0 := by
    have := col_ne_zero_of_injective _ hW 0
    rwa [mul_groupMatrix] at this
  have hwl : Q *ᵥ y l ≠ 0 := by
    have := col_ne_zero_of_injective _ hW 1
    rwa [mul_groupMatrix] at this
  have hpos : ∀ (t : Fin q) (U : Submodule Ω (Matrix (Fin (f + a)) (Fin (g + b)) Ω)),
      P *ᵥ x t ≠ 0 → Q *ᵥ y t ≠ 0 → vecMulVec (P *ᵥ x t) (Q *ᵥ y t) ∈ U →
        1 ≤ finrank Ω ↥(S ⊓ U) := by
    intro t U hv hw hU
    have ho : vecMulVec (P *ᵥ x t) (Q *ᵥ y t) ∈ S ⊓ U :=
      ⟨Submodule.subset_span ⟨t, rfl⟩, hU⟩
    by_contra hlt
    have h0 : finrank Ω ↥(S ⊓ U) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at h0
    rw [h0] at ho
    exact vecMulVec_ne_zero hv hw ((Submodule.mem_bot _).mp ho)
  have hSUh : 1 ≤ finrank Ω ↥(S ⊓ Uh) :=
    hpos h Uh hvh hwh ⟨(P *ᵥ x h, 0), by simp [tangentLin_apply]⟩
  have hSUl : 1 ≤ finrank Ω ↥(S ⊓ Ul) :=
    hpos l Ul hvl hwl ⟨(P *ᵥ x l, 0), by simp [tangentLin_apply]⟩
  -- The quotient by the pair kills both tangent spans.
  set π := sandwich Ak Bk
  have hker : Uh ⊔ Ul ≤ LinearMap.ker π := by
    refine sup_le ?_ ?_
    · rintro _ ⟨e, rfl⟩
      have hA0 : Ak *ᵥ (P *ᵥ x h) = 0 := hAk 0
      have hB0 : Bk *ᵥ (Q *ᵥ y h) = 0 := hBk 0
      rw [LinearMap.mem_ker, tangentLin_apply, map_add, sandwich_vecMulVec, sandwich_vecMulVec,
        hA0, hB0]
      ext i j
      simp
    · rintro _ ⟨e, rfl⟩
      have hA1 : Ak *ᵥ (P *ᵥ x l) = 0 := hAk 1
      have hB1 : Bk *ᵥ (Q *ᵥ y l) = 0 := hBk 1
      rw [LinearMap.mem_ker, tangentLin_apply, map_add, sandwich_vecMulVec, sandwich_vecMulVec,
        hA1, hB1]
      ext i j
      simp
  have hsplit := finrank_map_add_finrank_inf_ker π S
  have hmap : S.map π = pairSpan (fun h => Ak *ᵥ (P *ᵥ x h)) (fun h => Bk *ᵥ (Q *ᵥ y h)) :=
    (pairSpan_mulVec Ak Bk _ _).symm
  have h4 : ρ ≤ finrank Ω (S.map π) := by rw [hmap]; exact hρ
  have h5 : finrank Ω ↥(S ⊓ (Uh ⊔ Ul)) ≤ finrank Ω ↥(S ⊓ LinearMap.ker π) :=
    Submodule.finrank_mono (inf_le_inf_left S hker)
  -- The dimension formulas.
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq S Uh
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq S Ul
  have e3 := Submodule.finrank_sup_add_finrank_inf_eq (S ⊔ Uh) (S ⊔ Ul)
  have e4 := Submodule.finrank_sup_add_finrank_inf_eq S (Uh ⊔ Ul)
  have e5 := Submodule.finrank_sup_add_finrank_inf_eq Uh Ul
  have e6 : S ⊔ Uh ⊔ (S ⊔ Ul) = S ⊔ (Uh ⊔ Ul) := by
    rw [sup_sup_sup_comm, sup_idem]
  rw [e6] at e3
  have e7 := Submodule.finrank_sup_add_finrank_inf_eq (Lsp ⊓ (S ⊔ Uh)) (Lsp ⊓ (S ⊔ Ul))
  have e8 : finrank Ω ↥(Lsp ⊓ (S ⊔ Uh) ⊔ Lsp ⊓ (S ⊔ Ul)) ≤ finrank Ω Lsp :=
    Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  have e9 : finrank Ω ↥(Lsp ⊓ (S ⊔ Uh) ⊓ (Lsp ⊓ (S ⊔ Ul))) ≤ finrank Ω ↥((S ⊔ Uh) ⊓ (S ⊔ Ul)) :=
    Submodule.finrank_mono (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
  omega

end Pair


section Individual

/-- A sum where all but at most one term are large. Let `X ≤ Y`, let every `b_i` be at least `X`,
and let at least one of any two distinct `b_i` be at least `Y`. Then
`[n > 0] X + (n - 1) Y ≤ ∑ b_i`. -/
theorem le_sum_of_all_but_one {n : ℕ} (bs : Fin n → ℕ) {X Y : ℕ} (hXY : X ≤ Y) (hX : ∀ i, X ≤ bs i)
    (hY : ∀ i j, i ≠ j → Y ≤ bs i ∨ Y ≤ bs j) :
    (if 0 < n then X else 0) + (n - 1) * Y ≤ ∑ i, bs i := by
  classical
  by_cases hall : ∀ i, Y ≤ bs i
  · have h1 : n * Y ≤ ∑ i, bs i := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hall i
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
    split_ifs with hn
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h1 ⊢
      nlinarith
    · have : n = 0 := by omega
      subst this
      simp
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hn : 0 < n := Fin.pos i₀
    have hothers : ∀ j ∈ Finset.univ.erase i₀, Y ≤ bs j := fun j hj => by
      rcases hY i₀ j (Finset.ne_of_mem_erase hj).symm with h | h
      · omega
      · exact h
    have h1 := Finset.sum_le_sum hothers
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ite_eq_left_iff.mpr (fun h => absurd hn h)]
    have := hX i₀
    omega

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- The individual bound of the joint span. In the setting of `groups_count`, let every single
index have nonzero projected vectors and a quotient bound `ρ₁`, and, with `two`, let every pair of
indices have independent projected vectors and a quotient bound `ρ₂`. Let `s_max` be at least the
pair rank of the projected vectors. Put `λ = q + lower - R₀`,
`D₁ = a + b + 1 + ρ₁ - [f = 0] - [g = 0]` and, with `two`, `γ = ⌊(R₀ + ρ₂ + 1 - 2 s_max) / 2⌋`, and
`γ = 0` otherwise. Then `[λ > 0] (D₁ - R₀) + (λ - 1) (D₁ + γ - R₀) ≤ C₀`.

Indeed, the opposite coordinates of each index outside a basis of the joint span modulo the pair
span satisfy at least `a + b + ρ₁ + [α = β = 0] - α β - Ω_h` linear conditions, where `α` and `β`
detect the membership of the factors in the images and `Ω_h` is the dimension of
`L ∩ (S + U_h)` for the tangent span `U_h` (`single_le_finrank`). Memberships cost `f` and `g`
degrees of freedom of the ordinary coordinates. Always `Ω_h ≤ R₀`, and for two distinct indices
`Ω_h + Ω_l + ρ₂ ≤ R₀ + 2 dim S` (`pair_le_finrank`), so all but at most one index have
`Ω_h ≤ dim S + ⌊(R₀ - ρ₂) / 2⌋`. -/
theorem individual_count (Kc : IntermediateField K Ω) {C₀ : ℕ} (hKc : Algebra.trdeg K Kc ≤ C₀)
    {q N M N' M' f a g b ρ₁ ρ₂ lower sMax : ℕ} (x : Fin q → Fin N → Ω) (y : Fin q → Fin M → Ω)
    (ξ : Fin q → Fin N' → Ω) (η : Fin q → Fin M' → Ω)
    (hind : AlgebraicIndependent K (allCoords x y ξ η))
    (Φ : Matrix (Fin f) (Fin N) Ω) (Gr : Matrix (Fin a) (Fin N) Ω)
    (Φ' : Matrix (Fin g) (Fin M) Ω) (Gr' : Matrix (Fin b) (Fin M) Ω)
    (A : Matrix (Fin a) (Fin N') Ω) (B : Matrix (Fin b) (Fin M') Ω)
    (hΦ : ∀ i j, Φ i j ∈ Kc) (hGr : ∀ i j, Gr i j ∈ Kc) (hΦ' : ∀ i j, Φ' i j ∈ Kc)
    (hGr' : ∀ i j, Gr' i j ∈ Kc) (hA : ∀ i j, A i j ∈ Kc) (hB : ∀ i j, B i j ∈ Kc)
    (hΦr : f ≤ Φ.rank) (hΦr' : g ≤ Φ'.rank) (hAr : a ≤ A.rank) (hBr : b ≤ B.rank)
    (hlower : lower ≤ pairRank (fun h => stackRows Φ Gr *ᵥ x h) (fun h => stackRows Φ' Gr' *ᵥ y h))
    (hsMax : pairRank (fun h => stackRows Φ Gr *ᵥ x h) (fun h => stackRows Φ' Gr' *ᵥ y h) ≤ sMax)
    (two : Bool)
    (hindep1 : ∀ σ : Fin 1 → Fin q, Function.Injective σ →
      Function.Injective (stackRows Φ Gr * groupMatrix x σ).mulVec ∧
      Function.Injective (stackRows Φ' Gr' * groupMatrix y σ).mulVec)
    (hρ1 : ∀ σ : Fin 1 → Fin q, Function.Injective σ → ∃ (m m' : ℕ)
      (Ak : Matrix (Fin m) (Fin (f + a)) Ω) (Bk : Matrix (Fin m') (Fin (g + b)) Ω),
      (∀ r, Ak *ᵥ (stackRows Φ Gr *ᵥ x (σ r)) = 0) ∧
      (∀ r, Bk *ᵥ (stackRows Φ' Gr' *ᵥ y (σ r)) = 0) ∧
      ρ₁ ≤ pairRank (fun h => Ak *ᵥ (stackRows Φ Gr *ᵥ x h))
        (fun h => Bk *ᵥ (stackRows Φ' Gr' *ᵥ y h)))
    (hindep2 : two = true → ∀ σ : Fin 2 → Fin q, Function.Injective σ →
      Function.Injective (stackRows Φ Gr * groupMatrix x σ).mulVec ∧
      Function.Injective (stackRows Φ' Gr' * groupMatrix y σ).mulVec)
    (hρ2 : two = true → ∀ σ : Fin 2 → Fin q, Function.Injective σ → ∃ (m m' : ℕ)
      (Ak : Matrix (Fin m) (Fin (f + a)) Ω) (Bk : Matrix (Fin m') (Fin (g + b)) Ω),
      (∀ r, Ak *ᵥ (stackRows Φ Gr *ᵥ x (σ r)) = 0) ∧
      (∀ r, Bk *ᵥ (stackRows Φ' Gr' *ᵥ y (σ r)) = 0) ∧
      ρ₂ ≤ pairRank (fun h => Ak *ᵥ (stackRows Φ Gr *ᵥ x h))
        (fun h => Bk *ᵥ (stackRows Φ' Gr' *ᵥ y h))) :
    (if 0 < q + lower - finrank Ω (Submodule.span Ω (Set.range
        (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η))) then
      a + b + 1 + ρ₁ - (if f = 0 then 1 else 0) - (if g = 0 then 1 else 0) -
        finrank Ω (Submodule.span Ω (Set.range
          (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η))) else 0) +
      (q + lower - finrank Ω (Submodule.span Ω (Set.range
        (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η))) - 1) *
      (a + b + 1 + ρ₁ - (if f = 0 then 1 else 0) - (if g = 0 then 1 else 0) +
        (if two = true then (finrank Ω (Submodule.span Ω (Set.range
          (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η))) + ρ₂ + 1 - 2 * sMax) / 2
          else 0) -
        finrank Ω (Submodule.span Ω (Set.range
          (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η)))) ≤ C₀ := by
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
  set lam := q + lower - R₀ with hlam
  have hBq : Bw.card ≤ q := by simpa using Finset.card_le_univ Bw
  have hlower' : lower ≤ finrank Ω S := hlower
  have hcount : lam * 1 + Bw.card ≤ q := by omega
  have hcard : Fintype.card (Fin lam × Fin 1) ≤ Fintype.card {h : Fin q // h ∉ Bw} := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  set gr : Fin lam × Fin 1 → Fin q := fun p => (e p).1 with hgrdef
  have hgr : Function.Injective gr := fun p p' h => e.injective (Subtype.ext h)
  have hgrB : ∀ p, gr p ∉ Bw := fun p => (e p).2
  have htotal := chain_count Kc hKc x y ξ η hind Φ Gr Φ' Gr' A B hΦ hGr hΦ' hGr' hA hB hΦr hΦr'
    Bw hBw2 gr hgr hgrB
  -- The indices.
  set hh : Fin lam → Fin q := fun i => gr (i, 0) with hhdef
  have hσeq : ∀ i, (fun r : Fin 1 => gr (i, r)) = fun _ => hh i := fun i =>
    funext fun r => by rw [Fin.fin_one_eq_zero r]
  have hhinj : Function.Injective hh := fun i j h => (Prod.mk.inj (hgr h)).1
  simp only [hσeq] at htotal
  set Ωf : Fin lam → ℕ := fun i => finrank Ω ↥(Lsp ⊓ (S ⊔
    LinearMap.range (tangentLin (P *ᵥ x (hh i)) (Q *ᵥ y (hh i))))) with hΩf
  set bs : Fin lam → ℕ := fun i => groupCond P Q A B x y ξ η (fun _ : Fin 1 => hh i) +
    (groupLoss Φ x (fun _ : Fin 1 => hh i) + groupLoss Φ' y (fun _ : Fin 1 => hh i)) with hbs
  have hsum : ∑ i, bs i ≤ C₀ := by
    rw [Finset.sum_add_distrib, add_comm]
    exact htotal
  -- The count of each index.
  set D₁ := a + b + 1 + ρ₁ - (if f = 0 then 1 else 0) - (if g = 0 then 1 else 0) with hD₁
  have hsingle : ∀ i, D₁ ≤ bs i + Ωf i := by
    intro i
    have hinj1 : Function.Injective (fun _ : Fin 1 => hh i) := fun r r' _ => Subsingleton.elim r r'
    obtain ⟨m₁, m₂, Ak, Bk, hAk, hBk, hρi⟩ := hρ1 _ hinj1
    obtain ⟨hV, hW⟩ := hindep1 _ hinj1
    have key : a + b + ρ₁ + (if (Φ * groupMatrix x (fun _ : Fin 1 => hh i)).rank = 1 ∧
        (Φ' * groupMatrix y (fun _ : Fin 1 => hh i)).rank = 1 then 1 else 0) + R₀ ≤
        finrank Ω ↥(Submodule.span Ω (Set.range (groupPsi P Q A B x y
          (fun _ : Fin 1 => hh i))) ⊔ Lsp) + Ωf i +
        (1 - (Φ * groupMatrix x (fun _ : Fin 1 => hh i)).rank) *
          (1 - (Φ' * groupMatrix y (fun _ : Fin 1 => hh i)).rank) :=
      single_le_finrank Φ Gr Φ' Gr' A B hAr hBr x y ξ η (hh i) hV hW Ak Bk (hAk 0) (hBk 0) hρi
    have hR : R₀ ≤ finrank Ω ↥(Submodule.span Ω (Set.range (groupPsi P Q A B x y
      (fun _ : Fin 1 => hh i))) ⊔ Lsp) := Submodule.finrank_mono le_sup_right
    have hρxf : (Φ * groupMatrix x (fun _ : Fin 1 => hh i)).rank ≤ f := Matrix.rank_le_height _
    have hρx1 : (Φ * groupMatrix x (fun _ : Fin 1 => hh i)).rank ≤ 1 := Matrix.rank_le_width _
    have hρyg : (Φ' * groupMatrix y (fun _ : Fin 1 => hh i)).rank ≤ g := Matrix.rank_le_height _
    have hρy1 : (Φ' * groupMatrix y (fun _ : Fin 1 => hh i)).rank ≤ 1 := Matrix.rank_le_width _
    show D₁ ≤ (finrank Ω ↥(Submodule.span Ω (Set.range (groupPsi P Q A B x y
        (fun _ : Fin 1 => hh i))) ⊔ Lsp) - R₀) + (groupLoss Φ x (fun _ : Fin 1 => hh i) +
        groupLoss Φ' y (fun _ : Fin 1 => hh i)) + Ωf i
    simp only [groupLoss, hD₁]
    generalize (Φ * groupMatrix x (fun _ : Fin 1 => hh i)).rank = ρx at key hρxf hρx1 ⊢
    generalize (Φ' * groupMatrix y (fun _ : Fin 1 => hh i)).rank = ρy at key hρyg hρy1 ⊢
    interval_cases ρx <;> interval_cases ρy <;> simp at key ⊢ <;> split_ifs at * <;> omega
  -- All but at most one index gain `γ`.
  have hΩR : ∀ i, Ωf i ≤ R₀ := fun i => Submodule.finrank_mono inf_le_left
  have hsS : finrank Ω S ≤ sMax := hsMax
  set γ := (if two = true then (R₀ + ρ₂ + 1 - 2 * sMax) / 2 else 0) with hγ
  have hX : ∀ i, D₁ - R₀ ≤ bs i := fun i => by
    have := hsingle i
    have := hΩR i
    omega
  have hgood : ∀ i, (two = true → ρ₂ ≤ finrank Ω S ∧ Ωf i ≤ finrank Ω S + (R₀ - ρ₂) / 2) →
      D₁ + γ - R₀ ≤ bs i := by
    intro i hi
    have h1 := hsingle i
    have h2 := hΩR i
    by_cases ht : two = true
    · obtain ⟨h3, h4⟩ := hi ht
      simp only [hγ, ht, ↓reduceIte]
      omega
    · simp only [hγ, ht, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hX i
  have hY : ∀ i j, i ≠ j → D₁ + γ - R₀ ≤ bs i ∨ D₁ + γ - R₀ ≤ bs j := by
    intro i j hij
    by_cases ht : two = true
    · have hσ : Function.Injective ![hh i, hh j] := by
        intro r r' hrr'
        fin_cases r <;> fin_cases r' <;> simp at hrr' ⊢
        · exact hij (hhinj hrr')
        · exact hij (hhinj hrr').symm
      obtain ⟨m₁, m₂, Ak, Bk, hAk, hBk, hρi⟩ := hρ2 ht _ hσ
      obtain ⟨hV, hW⟩ := hindep2 ht _ hσ
      have key : Ωf i + Ωf j + ρ₂ ≤ R₀ + 2 * finrank Ω S :=
        pair_le_finrank Φ Gr Φ' Gr' A B x y ξ η (hh i) (hh j) hV hW Ak Bk hAk hBk hρi
      have hρ₂s : ρ₂ ≤ finrank Ω S := hρi.trans (pairRank_mulVec_le Ak Bk _ _)
      by_cases hgi : Ωf i ≤ finrank Ω S + (R₀ - ρ₂) / 2
      · exact Or.inl (hgood i fun _ => ⟨hρ₂s, hgi⟩)
      · refine Or.inr (hgood j fun _ => ⟨hρ₂s, ?_⟩)
        omega
    · exact Or.inl (hgood i fun h => absurd h ht)
  have hXY : D₁ - R₀ ≤ D₁ + γ - R₀ := by omega
  exact (le_sum_of_all_but_one bs hXY hX hY).trans hsum

end Individual

end OpenTanuki.Additivity.ExplicitPair.StripBound
