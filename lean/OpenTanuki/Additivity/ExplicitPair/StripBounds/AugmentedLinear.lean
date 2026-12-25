import OpenTanuki.Additivity.ExplicitPair.StripBounds.ImageRecurrence

/-!
# Strip bounds: linear algebra of the joint span of ordinary pairs and shifted sums

Let `v_h ∈ F^{f + a}` and `w_h ∈ F^{g + b}`, `h < q`, be vectors over a field `F`. A *shifted
sum* is a matrix `u_h w_hᵀ + v_h t_hᵀ` whose vectors `u_h` and `t_h` vanish in the first `f`
and `g` coordinates. This module collects the linear algebra behind lower bounds for the
dimension of the span of the pair products `v_h w_hᵀ` and of shifted sums.

* Annihilated matrices (`finrank_le_of_mul_eq_zero`). For matrices `A` and `B`, every space of
  `k × k'` matrices `Θ` with `A Θ = 0` and `Θ Bᵀ = 0` has dimension at most
  `(k - rank A)(k' - rank B)`.
* Solutions of `U Wᵀ + V Tᵀ = 0` (`finrank_le_of_mul_add_mul_eq_zero`). If `V` and `W` have
  independent columns, the pairs `(U, T)` with `D U = 0` and `D' T = 0` form a space of
  dimension at most `(k - rank (D V))(k - rank (D' W))`.
* Groups of indices (`le_finrank_add_of_shifted`, `group_le_finrank`). For a group `σ` of `k`
  indices with independent vectors `v_{σ r}` and `w_{σ r}`, the products `(0, u) w_{σ r}ᵀ` and
  `v_{σ r} (0, t)ᵀ` span a space of dimension at least `k a + k b - α β`. Here `α` and `β` are
  the dimensions of the intersections of the spans of the `v_{σ r}` and `w_{σ r}` with the last
  `a` and `b` coordinates. Together with a quotient that kills the vectors of the group and
  keeps a pair rank `ρ`, this gives `k a + k b + ρ ≤ dim (T + L) + α β` for the span `T` of the
  shifted products of the group and the joint span `L`.
* A family modulo a subspace (`exists_finset_sup_span`). Some set `B` of indices with
  `|B| + dim S ≤ dim (S + span d)` satisfies `S + span d ≤ S + span (d_h)_{h ∈ B}`.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki

section Frames

variable {L : Type*} [Field L]


/-- A matrix with injective `mulVec` has a left inverse. -/
theorem exists_leftInverse_matrix {m k : ℕ} (V : Matrix (Fin m) (Fin k) L)
    (hV : Function.Injective V.mulVec) : ∃ V' : Matrix (Fin k) (Fin m) L, V' * V = 1 := by
  obtain ⟨g, hg⟩ := V.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hV)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id,
    show LinearMap.toMatrix' V.mulVecLin = V from LinearMap.toMatrix'_toLin' V] at this

/-- A frame of the kernel of a matrix. For an `r × k` matrix `A` there are matrices `K` and `K'`
of sizes `k × (k - rank A)` and `(k - rank A) × k` with `K K' v = v` for every `v` with
`A v = 0`. -/
theorem exists_kernel_frame {r k : ℕ} (A : Matrix (Fin r) (Fin k) L) :
    ∃ (K : Matrix (Fin k) (Fin (k - A.rank)) L) (K' : Matrix (Fin (k - A.rank)) (Fin k) L),
      ∀ v, A *ᵥ v = 0 → K *ᵥ (K' *ᵥ v) = v := by
  classical
  have hκ : finrank L (LinearMap.ker A.mulVecLin) = k - A.rank := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fin_fun] at h1
    have h2 : A.rank = finrank L (LinearMap.range A.mulVecLin) := rfl
    omega
  set κ := LinearMap.ker A.mulVecLin
  let b : Basis (Fin (k - A.rank)) L κ := Module.finBasisOfFinrankEq L κ hκ
  obtain ⟨g, hg⟩ := κ.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype κ)
  refine ⟨Matrix.of fun i c => (b c : Fin k → L) i,
    LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ g), fun v hv => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  have hgv : g v = ⟨v, hv⟩ := by
    have := LinearMap.congr_fun hg ⟨v, hv⟩
    simpa using this
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hgv]
  funext i
  have hsum := b.sum_equivFun ⟨v, hv⟩
  have := congrArg (fun w : κ => (w : Fin k → L) i) hsum
  simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at this
  rw [← this]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- The dimension of a space of matrices annihilated on both sides. Let `A` be an `r × k` matrix
and `B` an `r' × k'` matrix. Every space of `k × k'` matrices `Θ` with `A Θ = 0` and
`Θ Bᵀ = 0` has dimension at most `(k - rank A)(k' - rank B)`. -/
theorem finrank_le_of_mul_eq_zero {r r' k k' : ℕ} (A : Matrix (Fin r) (Fin k) L)
    (B : Matrix (Fin r') (Fin k') L) (W : Submodule L (Matrix (Fin k) (Fin k') L))
    (hW : ∀ Θ ∈ W, A * Θ = 0 ∧ Θ * Bᵀ = 0) :
    finrank L W ≤ (k - A.rank) * (k' - B.rank) := by
  classical
  obtain ⟨KA, LA, hA⟩ := exists_kernel_frame A
  obtain ⟨KB, LB, hB⟩ := exists_kernel_frame B
  -- Every `Θ` in `W` is recovered from `LA Θ LBᵀ`.
  have hrec : ∀ Θ ∈ W, KA * (LA * Θ * LBᵀ) * KBᵀ = Θ := by
    intro Θ hΘ
    obtain ⟨h1, h2⟩ := hW Θ hΘ
    have hcol : KA * (LA * Θ) = Θ := by
      ext i j
      have hv : A *ᵥ (fun i => Θ i j) = 0 := by
        funext t
        have := congrFun (congrFun h1 t) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
      have := congrFun (hA _ hv) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum] using this
    have hrow : Θ * LBᵀ * KBᵀ = Θ := by
      ext i j
      have hv : B *ᵥ Θ i = 0 := by
        funext t
        have := congrFun (congrFun h2 i) t
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this
      have := congrFun (hB _ hv) j
      rw [← this]
      have e : (Θ * LBᵀ * KBᵀ) i j = (KB *ᵥ (LB *ᵥ Θ i)) j := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.transpose_mul]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      exact e
    calc KA * (LA * Θ * LBᵀ) * KBᵀ = KA * (LA * Θ) * LBᵀ * KBᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Θ * LBᵀ * KBᵀ := by rw [hcol]
      _ = Θ := hrow
  let Λ := sandwich LA LB
  have hΛ : ∀ Θ, Λ Θ = LA * Θ * LBᵀ := fun Θ => rfl
  have hinj : W ⊓ LinearMap.ker Λ = ⊥ := by
    rw [eq_bot_iff]
    intro Θ hΘk
    obtain ⟨hΘ, hk⟩ := Submodule.mem_inf.mp hΘk
    rw [LinearMap.mem_ker, hΛ] at hk
    rw [Submodule.mem_bot, ← hrec Θ hΘ, hk, Matrix.mul_zero, Matrix.zero_mul]
  have hsplit := finrank_map_add_finrank_inf_ker Λ W
  rw [hinj, finrank_bot, add_zero] at hsplit
  rw [← hsplit]
  refine (Submodule.finrank_le _).trans (le_of_eq ?_)
  rw [Module.finrank_matrix]
  simp

/-- Solutions of `U Wᵀ + V Tᵀ = 0` with constrained factors. Let `V` and `W` be matrices with `k`
columns and injective `mulVec`, and let `D` and `D'` be matrices with as many columns as `V` and
`W` have rows. Every space of pairs `(U, T)` of matrices with `D U = 0`, `D' T = 0` and
`U Wᵀ + V Tᵀ = 0` has dimension at most `(k - rank (D V)) (k - rank (D' W))`.

Indeed, `Θ = V⁺ U` for a left inverse `V⁺` of `V` determines the pair, through `U = V Θ` and
`Tᵀ = -Θ Wᵀ`, and it satisfies `(D V) Θ = 0` and `Θ (D' W)ᵀ = 0`. -/
theorem finrank_le_of_mul_add_mul_eq_zero {m n k f g : ℕ} (V : Matrix (Fin m) (Fin k) L)
    (W : Matrix (Fin n) (Fin k) L) (hV : Function.Injective V.mulVec)
    (hW : Function.Injective W.mulVec) (D : Matrix (Fin f) (Fin m) L)
    (D' : Matrix (Fin g) (Fin n) L)
    (𝒦 : Submodule L (Matrix (Fin m) (Fin k) L × Matrix (Fin n) (Fin k) L))
    (h𝒦 : ∀ UT ∈ 𝒦, D * UT.1 = 0 ∧ D' * UT.2 = 0 ∧ UT.1 * Wᵀ + V * UT.2ᵀ = 0) :
    finrank L 𝒦 ≤ (k - (D * V).rank) * (k - (D' * W).rank) := by
  classical
  obtain ⟨V', hV'⟩ := exists_leftInverse_matrix V hV
  obtain ⟨W', hW'⟩ := exists_leftInverse_matrix W hW
  let Λ : (Matrix (Fin m) (Fin k) L × Matrix (Fin n) (Fin k) L) →ₗ[L] Matrix (Fin k) (Fin k) L :=
    { toFun := fun UT => V' * UT.1
      map_add' := fun UT UT' => by simp [Matrix.mul_add]
      map_smul' := fun c UT => by simp }
  have hΛ : ∀ UT, Λ UT = V' * UT.1 := fun UT => rfl
  -- The two identities `U = V Θ` and `Tᵀ = - Θ Wᵀ` on `𝒦`.
  have hU : ∀ UT ∈ 𝒦, UT.1 = V * (V' * UT.1) := by
    intro UT hUT
    obtain ⟨-, -, h3⟩ := h𝒦 UT hUT
    have e1 : UT.1 * Wᵀ = -(V * UT.2ᵀ) := eq_neg_of_add_eq_zero_left h3
    have e2 : UT.1 = -(V * (UT.2ᵀ * W'ᵀ)) := by
      have : UT.1 = UT.1 * Wᵀ * W'ᵀ := by
        rw [Matrix.mul_assoc, ← Matrix.transpose_mul, hW', Matrix.transpose_one, Matrix.mul_one]
      rw [this, e1, Matrix.neg_mul, Matrix.mul_assoc]
    rw [e2, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc V' V, hV', Matrix.one_mul]
  have hT : ∀ UT ∈ 𝒦, UT.2ᵀ = -(V' * UT.1 * Wᵀ) := by
    intro UT hUT
    obtain ⟨-, -, h3⟩ := h𝒦 UT hUT
    have e1 : V * UT.2ᵀ = -(UT.1 * Wᵀ) := eq_neg_of_add_eq_zero_right h3
    calc UT.2ᵀ = V' * (V * UT.2ᵀ) := by rw [← Matrix.mul_assoc, hV', Matrix.one_mul]
      _ = -(V' * UT.1 * Wᵀ) := by rw [e1, Matrix.mul_neg, Matrix.mul_assoc]
  have hinj : 𝒦 ⊓ LinearMap.ker Λ = ⊥ := by
    rw [eq_bot_iff]
    intro UT hUTk
    obtain ⟨hUT, hk⟩ := Submodule.mem_inf.mp hUTk
    rw [LinearMap.mem_ker, hΛ] at hk
    have h1 : UT.1 = 0 := by rw [hU UT hUT, hk, Matrix.mul_zero]
    have h2 : UT.2 = 0 := by
      have := hT UT hUT
      rw [hk, Matrix.zero_mul, neg_zero] at this
      rw [← Matrix.transpose_transpose UT.2, this, Matrix.transpose_zero]
    rw [Submodule.mem_bot]
    exact Prod.ext h1 h2
  have hsplit := finrank_map_add_finrank_inf_ker Λ 𝒦
  rw [hinj, finrank_bot, add_zero] at hsplit
  rw [← hsplit]
  refine finrank_le_of_mul_eq_zero (D * V) (D' * W) _ ?_
  rintro Θ ⟨UT, hUT, rfl⟩
  obtain ⟨h1, h2, -⟩ := h𝒦 UT hUT
  refine ⟨?_, ?_⟩
  · rw [hΛ, Matrix.mul_assoc, ← hU UT hUT, h1]
  · have : UT.2ᵀ * D'ᵀ = 0 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_zero]
    rw [hΛ, Matrix.transpose_mul, ← Matrix.mul_assoc]
    have e := hT UT hUT
    rw [show V' * UT.1 * Wᵀ = -UT.2ᵀ by rw [e, neg_neg], Matrix.neg_mul, this, neg_zero]


end Frames

section Helpers

variable {Ω : Type*} [Field Ω]

/-- A family modulo a subspace. Let `S` be a subspace and `d_h` finitely many vectors. Some set
`B` of indices with `|B| + dim S ≤ dim (S + span d)` satisfies `S + span d ≤ S + span (d_h)_{h ∈ B}`.
-/
theorem exists_finset_sup_span {V : Type*} [AddCommGroup V] [Module Ω V] [FiniteDimensional Ω V]
    (S : Submodule Ω V) {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → V) :
    ∃ B : Finset ι, B.card + finrank Ω S ≤ finrank Ω ↥(S ⊔ Submodule.span Ω (Set.range d)) ∧
      S ⊔ Submodule.span Ω (Set.range d) ≤ S ⊔ Submodule.span Ω (d '' B) := by
  classical
  set π := S.mkQ
  obtain ⟨κ, ι₀, hι₀, hspan, hli⟩ := exists_linearIndependent' Ω (π ∘ d)
  have : Finite κ := Finite.of_injective ι₀ hι₀
  have : Fintype κ := Fintype.ofFinite κ
  refine ⟨Finset.univ.image ι₀, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hι₀, Finset.card_univ]
    have hκ : Fintype.card κ = finrank Ω ((S ⊔ Submodule.span Ω (Set.range d)).map π) := by
      rw [← finrank_span_eq_card hli, hspan, Submodule.map_sup, Submodule.map_span,
        Submodule.mkQ_map_self, bot_sup_eq, ← Set.range_comp]
    have hsplit := finrank_map_add_finrank_inf_ker π (S ⊔ Submodule.span Ω (Set.range d))
    rw [Submodule.ker_mkQ, inf_eq_right.mpr le_sup_left] at hsplit
    omega
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨h, rfl⟩
    have h1 : π (d h) ∈ (Submodule.span Ω (Set.range (d ∘ ι₀))).map π := by
      rw [Submodule.map_span, ← Set.range_comp]
      show (π ∘ d) h ∈ Submodule.span Ω (Set.range (π ∘ d ∘ ι₀))
      rw [show π ∘ d ∘ ι₀ = (π ∘ d) ∘ ι₀ from rfl, hspan]
      exact Submodule.subset_span ⟨h, rfl⟩
    obtain ⟨y, hy, hyd⟩ := h1
    have hdiff : d h - y ∈ S := by
      rw [← Submodule.ker_mkQ S, LinearMap.mem_ker, map_sub, hyd, sub_self]
    have hy' : y ∈ Submodule.span Ω (d '' (Finset.univ.image ι₀ : Finset ι)) := by
      have : Set.range (d ∘ ι₀) = d '' (Finset.univ.image ι₀ : Finset ι) := by
        ext v
        simp
      rwa [← this]
    rw [show d h = (d h - y) + y by abel]
    exact Submodule.add_mem_sup hdiff hy'

/-- The selector of the first `f` of `f + a` coordinates. -/
def topRows (f a : ℕ) : Matrix (Fin f) (Fin (f + a)) Ω :=
  Matrix.of fun i j => if j = Fin.castAdd a i then 1 else 0

/-- The selector `topRows f a` keeps the first `f` rows. -/
theorem topRows_mul {f a : ℕ} {n : Type*} [Fintype n] (M : Matrix (Fin (f + a)) n Ω) :
    topRows f a * M = M.submatrix (Fin.castAdd a) id := by
  ext i j
  simp [topRows, Matrix.mul_apply]

/-- The matrix `(0; 1)` that places a vector of length `a` in the last `a` of `f + a`
coordinates. -/
def lowerEmbed (f a : ℕ) : Matrix (Fin (f + a)) (Fin a) Ω := stackRows 0 1

/-- The matrix `lowerEmbed f a` maps `u` to `(0, u)`. -/
theorem lowerEmbed_mulVec {f a : ℕ} (u : Fin a → Ω) :
    lowerEmbed f a *ᵥ u = Fin.append (0 : Fin f → Ω) u := by
  rw [lowerEmbed, stackRows_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec]

/-- The first `f` coordinates of `(0, u)` vanish. -/
theorem topRows_mul_lowerEmbed {f a : ℕ} :
    (topRows f a : Matrix (Fin f) (Fin (f + a)) Ω) *
      (lowerEmbed f a : Matrix (Fin (f + a)) (Fin a) Ω) = 0 := by
  rw [topRows_mul]
  ext i j
  simp [lowerEmbed]

/-- The product `M Nᵀ` is the sum of the products of the columns. -/
theorem mul_transpose_eq_sum {m n k : ℕ} (M : Matrix (Fin m) (Fin k) Ω)
    (N : Matrix (Fin n) (Fin k) Ω) :
    M * Nᵀ = ∑ r, vecMulVec (fun i => M i r) (fun j => N j r) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-- The span of the shifted products of a group of indices. Let `V` and `W` be matrices with `k`
columns `v_r` and `w_r` and injective `mulVec`, of heights `f + a` and `g + b`. Let `T` contain
every product `(0, u) w_rᵀ` and `v_r (0, t)ᵀ`. Then
`k a + k b ≤ dim T + (k - ρ) (k - ρ')`, where `ρ` and `ρ'` are the ranks of the first `f` rows of
`V` and the first `g` rows of `W`. -/
theorem le_finrank_add_of_shifted {f a g b k : ℕ} (V : Matrix (Fin (f + a)) (Fin k) Ω)
    (W : Matrix (Fin (g + b)) (Fin k) Ω) (hV : Function.Injective V.mulVec)
    (hW : Function.Injective W.mulVec) (T : Submodule Ω (Matrix (Fin (f + a)) (Fin (g + b)) Ω))
    (hT1 : ∀ r (u : Fin a → Ω), vecMulVec (Fin.append 0 u) (fun j => W j r) ∈ T)
    (hT2 : ∀ r (t : Fin b → Ω), vecMulVec (fun i => V i r) (Fin.append 0 t) ∈ T) :
    k * a + k * b ≤ finrank Ω T + (k - (V.submatrix (Fin.castAdd a) id).rank) *
      (k - (W.submatrix (Fin.castAdd b) id).rank) := by
  classical
  let Ea : Matrix (Fin (f + a)) (Fin a) Ω := lowerEmbed f a
  let Eb : Matrix (Fin (g + b)) (Fin b) Ω := lowerEmbed g b
  let ψ : (Matrix (Fin a) (Fin k) Ω × Matrix (Fin b) (Fin k) Ω) →ₗ[Ω]
      Matrix (Fin (f + a)) (Fin (g + b)) Ω :=
    { toFun := fun p => Ea * p.1 * Wᵀ + V * (Eb * p.2)ᵀ
      map_add' := fun p p' => by
        simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul,
          Matrix.transpose_add]
        abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.transpose_smul, RingHom.id_apply, smul_add] }
  have hψ : ∀ p, ψ p = Ea * p.1 * Wᵀ + V * (Eb * p.2)ᵀ := fun p => rfl
  -- The range lies in `T`.
  have hcol : ∀ {n m : ℕ} (P : Matrix (Fin m) (Fin k) Ω) (r : Fin k),
      (fun i => ((lowerEmbed n m : Matrix (Fin (n + m)) (Fin m) Ω) * P) i r) =
        Fin.append 0 (fun i => P i r) := by
    intro n m P r
    rw [← lowerEmbed_mulVec]
    funext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hrange : LinearMap.range ψ ≤ T := by
    rintro _ ⟨p, rfl⟩
    rw [hψ, mul_transpose_eq_sum (Ea * p.1) W, mul_transpose_eq_sum V (Eb * p.2)]
    refine add_mem (sum_mem fun r _ => ?_) (sum_mem fun r _ => ?_)
    · rw [hcol]
      exact hT1 r _
    · rw [hcol]
      exact hT2 r _
  -- The kernel embeds into the solutions of `U Wᵀ + V Tᵀ = 0`.
  let ι : (Matrix (Fin a) (Fin k) Ω × Matrix (Fin b) (Fin k) Ω) →ₗ[Ω]
      (Matrix (Fin (f + a)) (Fin k) Ω × Matrix (Fin (g + b)) (Fin k) Ω) :=
    { toFun := fun p => (Ea * p.1, Eb * p.2)
      map_add' := fun p p' => by simp [Matrix.mul_add]
      map_smul' := fun c p => by simp }
  have hιinj : LinearMap.ker ψ ⊓ LinearMap.ker ι = ⊥ := by
    rw [eq_bot_iff]
    intro p hp
    obtain ⟨-, hk⟩ := Submodule.mem_inf.mp hp
    rw [LinearMap.mem_ker] at hk
    have h1 : Ea * p.1 = 0 := congrArg Prod.fst hk
    have h2 : Eb * p.2 = 0 := congrArg Prod.snd hk
    have e1 : p.1 = 0 := by
      ext i j
      have := congrFun (congrFun h1 (Fin.natAdd f i)) j
      simpa [Ea, lowerEmbed, Matrix.mul_apply, Matrix.one_apply] using this
    have e2 : p.2 = 0 := by
      ext i j
      have := congrFun (congrFun h2 (Fin.natAdd g i)) j
      simpa [Eb, lowerEmbed, Matrix.mul_apply, Matrix.one_apply] using this
    rw [Submodule.mem_bot]
    exact Prod.ext e1 e2
  have hker : finrank Ω (LinearMap.ker ψ) ≤ (k - (V.submatrix (Fin.castAdd a) id).rank) *
      (k - (W.submatrix (Fin.castAdd b) id).rank) := by
    have hsplit := finrank_map_add_finrank_inf_ker ι (LinearMap.ker ψ)
    rw [hιinj, finrank_bot, add_zero] at hsplit
    rw [← hsplit, ← topRows_mul V, ← topRows_mul W]
    refine finrank_le_of_mul_add_mul_eq_zero V W hV hW (topRows f a) (topRows g b) _ ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hψ] at hp
    refine ⟨?_, ?_, hp⟩
    · show topRows f a * (Ea * p.1) = 0
      rw [← Matrix.mul_assoc, topRows_mul_lowerEmbed, Matrix.zero_mul]
    · show topRows g b * (Eb * p.2) = 0
      rw [← Matrix.mul_assoc, topRows_mul_lowerEmbed, Matrix.zero_mul]
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_matrix] at hrn
  simp only [Fintype.card_fin, Module.finrank_self, mul_one] at hrn
  have := Submodule.finrank_mono hrange
  rw [mul_comm k a, mul_comm k b]
  omega

end Helpers

section Gens

variable {Ω : Type*} [Field Ω]

/-- The generators of the joint span of ordinary pairs and shifted sums. With `v_h = P x_h`,
`w_h = Q y_h`, `u_h = (0, A ξ_h)` and `t_h = (0, B η_h)`, these are the pair products `v_h w_hᵀ`
and the shifted sums `u_h w_hᵀ + v_h t_hᵀ`. -/
def shiftGens {q N M N' M' f a g b : ℕ} (P : Matrix (Fin (f + a)) (Fin N) Ω)
    (Q : Matrix (Fin (g + b)) (Fin M) Ω) (A : Matrix (Fin a) (Fin N') Ω)
    (B : Matrix (Fin b) (Fin M') Ω) (x : Fin q → Fin N → Ω) (y : Fin q → Fin M → Ω)
    (ξ : Fin q → Fin N' → Ω) (η : Fin q → Fin M' → Ω) :
    Fin q ⊕ Fin q → Matrix (Fin (f + a)) (Fin (g + b)) Ω
  | Sum.inl h => vecMulVec (P *ᵥ x h) (Q *ᵥ y h)
  | Sum.inr h => vecMulVec (Fin.append 0 (A *ᵥ ξ h)) (Q *ᵥ y h) +
      vecMulVec (P *ᵥ x h) (Fin.append 0 (B *ᵥ η h))

end Gens

section Group

variable {Ω : Type*} [Field Ω]

/-- Linearity of `(0, A ξ) wᵀ` in `ξ`: it is `∑ ξ_c (0, A e_c) wᵀ`. -/
theorem sum_smul_vecMulVec_append_left {f a N' n : ℕ} (A : Matrix (Fin a) (Fin N') Ω)
    (ξ : Fin N' → Ω) (w : Fin n → Ω) :
    ∑ c, ξ c • vecMulVec (Fin.append (0 : Fin f → Ω) (fun t => A t c)) w =
      vecMulVec (Fin.append 0 (A *ᵥ ξ)) w := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  refine Fin.addCases (fun i => ?_) (fun t => ?_) i
  · simp
  · simp only [Fin.append_right, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring

/-- Linearity of `v (0, B η)ᵀ` in `η`: it is `∑ η_c v (0, B e_c)ᵀ`. -/
theorem sum_smul_vecMulVec_append_right {g b M' m : ℕ} (B : Matrix (Fin b) (Fin M') Ω)
    (η : Fin M' → Ω) (v : Fin m → Ω) :
    ∑ c, η c • vecMulVec v (Fin.append (0 : Fin g → Ω) (fun t => B t c)) =
      vecMulVec v (Fin.append 0 (B *ᵥ η)) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  refine Fin.addCases (fun j => ?_) (fun t => ?_) j
  · simp
  · simp only [Fin.append_right, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring

/-- The shifted products of a group `σ` of indices: `(0, A e_c) w_{σ r}ᵀ` and
`v_{σ r} (0, B e_c)ᵀ`. -/
def groupPsi {q N M N' M' f a g b k : ℕ} (P : Matrix (Fin (f + a)) (Fin N) Ω)
    (Q : Matrix (Fin (g + b)) (Fin M) Ω) (A : Matrix (Fin a) (Fin N') Ω)
    (B : Matrix (Fin b) (Fin M') Ω) (x : Fin q → Fin N → Ω) (y : Fin q → Fin M → Ω)
    (σ : Fin k → Fin q) : Fin k × (Fin N' ⊕ Fin M') → Matrix (Fin (f + a)) (Fin (g + b)) Ω :=
  fun p => Sum.elim (fun c => vecMulVec (Fin.append 0 (fun t => A t c)) (Q *ᵥ y (σ p.1)))
    (fun c => vecMulVec (P *ᵥ x (σ p.1)) (Fin.append 0 (fun t => B t c))) p.2

/-- The opposite coordinates of a group `σ` of indices. -/
def groupCoords {q N' M' k : ℕ} (ξ : Fin q → Fin N' → Ω) (η : Fin q → Fin M' → Ω)
    (σ : Fin k → Fin q) : Fin k × (Fin N' ⊕ Fin M') → Ω :=
  fun p => Sum.elim (ξ (σ p.1)) (η (σ p.1)) p.2

/-- The shifted products of a group, weighted by the opposite coordinates of the group, add up to
the sum of the shifted sums of the group. -/
theorem sum_groupCoords_smul_groupPsi {q N M N' M' f a g b k : ℕ}
    (P : Matrix (Fin (f + a)) (Fin N) Ω) (Q : Matrix (Fin (g + b)) (Fin M) Ω)
    (A : Matrix (Fin a) (Fin N') Ω) (B : Matrix (Fin b) (Fin M') Ω) (x : Fin q → Fin N → Ω)
    (y : Fin q → Fin M → Ω) (ξ : Fin q → Fin N' → Ω) (η : Fin q → Fin M' → Ω)
    (σ : Fin k → Fin q) :
    ∑ p, groupCoords ξ η σ p • groupPsi P Q A B x y σ p =
      ∑ r, shiftGens P Q A B x y ξ η (Sum.inr (σ r)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [groupCoords, groupPsi, Sum.elim_inl, Sum.elim_inr, shiftGens]
  rw [sum_smul_vecMulVec_append_left, sum_smul_vecMulVec_append_right]

/-- The columns of a group: the `N × k` matrix with columns `x_{σ r}`. -/
def groupMatrix {q N k : ℕ} (x : Fin q → Fin N → Ω) (σ : Fin k → Fin q) :
    Matrix (Fin N) (Fin k) Ω :=
  Matrix.of fun c r => x (σ r) c

/-- The product `P X_σ` has the columns `P x_{σ r}`. -/
theorem mul_groupMatrix {q N n k : ℕ} (P : Matrix (Fin n) (Fin N) Ω) (x : Fin q → Fin N → Ω)
    (σ : Fin k → Fin q) :
    P * groupMatrix x σ = Matrix.of fun i r => (P *ᵥ x (σ r)) i := by
  ext i r
  simp [groupMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- The first `f` rows of `(Φ; Gr) X` are `Φ X`. -/
theorem stackRows_mul_submatrix {f a N k : ℕ} (Φ : Matrix (Fin f) (Fin N) Ω)
    (Gr : Matrix (Fin a) (Fin N) Ω) (X : Matrix (Fin N) (Fin k) Ω) :
    (stackRows Φ Gr * X).submatrix (Fin.castAdd a) id = Φ * X := by
  ext i r
  simp [Matrix.mul_apply]

/-- The dimension count of one group. Let `v_h = P x_h` and `w_h = Q y_h` with `P = (Φ; Gr)` and
`Q = (Φ'; Gr')`, and let `A` and `B` have full row ranks `a` and `b`. Let `σ` be a group of `k`
indices whose vectors `v_{σ r}` and `w_{σ r}` are linearly independent, and suppose that matrices
`Ak` and `Bk` kill these vectors and leave a pair rank at least `ρ`. Let `T` be the span of the
shifted products of the group and `L` the joint span. Then
`k a + k b + ρ ≤ dim (T + L) + (k - ρ_x)(k - ρ_y)`, where `ρ_x` and `ρ_y` are the ranks of
`Φ X_σ` and `Φ' Y_σ`. -/
theorem group_le_finrank {q N M N' M' f a g b k m m' ρ : ℕ} (Φ : Matrix (Fin f) (Fin N) Ω)
    (Gr : Matrix (Fin a) (Fin N) Ω) (Φ' : Matrix (Fin g) (Fin M) Ω)
    (Gr' : Matrix (Fin b) (Fin M) Ω) (A : Matrix (Fin a) (Fin N') Ω)
    (B : Matrix (Fin b) (Fin M') Ω) (hAr : a ≤ A.rank) (hBr : b ≤ B.rank)
    (x : Fin q → Fin N → Ω) (y : Fin q → Fin M → Ω) (ξ : Fin q → Fin N' → Ω)
    (η : Fin q → Fin M' → Ω) (σ : Fin k → Fin q)
    (hV : Function.Injective (stackRows Φ Gr * groupMatrix x σ).mulVec)
    (hW : Function.Injective (stackRows Φ' Gr' * groupMatrix y σ).mulVec)
    (Ak : Matrix (Fin m) (Fin (f + a)) Ω) (Bk : Matrix (Fin m') (Fin (g + b)) Ω)
    (hAk : ∀ r, Ak *ᵥ (stackRows Φ Gr *ᵥ x (σ r)) = 0)
    (hBk : ∀ r, Bk *ᵥ (stackRows Φ' Gr' *ᵥ y (σ r)) = 0)
    (hρ : ρ ≤ pairRank (fun h => Ak *ᵥ (stackRows Φ Gr *ᵥ x h))
      (fun h => Bk *ᵥ (stackRows Φ' Gr' *ᵥ y h))) :
    k * a + k * b + ρ ≤
      finrank Ω ↥(Submodule.span Ω (Set.range
          (groupPsi (stackRows Φ Gr) (stackRows Φ' Gr') A B x y σ)) ⊔
        Submodule.span Ω (Set.range (shiftGens (stackRows Φ Gr) (stackRows Φ' Gr') A B x y ξ η))) +
        (k - (Φ * groupMatrix x σ).rank) * (k - (Φ' * groupMatrix y σ).rank) := by
  classical
  set P := stackRows Φ Gr
  set Q := stackRows Φ' Gr'
  set T := Submodule.span Ω (Set.range (groupPsi P Q A B x y σ))
  set Lsp := Submodule.span Ω (Set.range (shiftGens P Q A B x y ξ η))
  set S := pairSpan (fun h => P *ᵥ x h) (fun h => Q *ᵥ y h)
  have hSL : S ≤ Lsp := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl h, rfl⟩
  have hAs : Function.Surjective A.mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    exact le_antisymm A.rank_le_height hAr
  have hBs : Function.Surjective B.mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    exact le_antisymm B.rank_le_height hBr
  -- The count of the shifted products.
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
  rw [stackRows_mul_submatrix, stackRows_mul_submatrix] at h1
  -- The shifted products lie in the kernel of the quotient by the group.
  set π := sandwich Ak Bk
  have hTker : T ≤ LinearMap.ker π := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨r, c | c⟩, rfl⟩
    · show π (vecMulVec _ _) = 0
      rw [sandwich_vecMulVec, hBk r]
      ext i j
      simp [vecMulVec_apply]
    · show π (vecMulVec _ _) = 0
      rw [sandwich_vecMulVec, hAk r]
      ext i j
      simp [vecMulVec_apply]
  have h2 : finrank Ω ↥(T ⊓ S) + ρ ≤ finrank Ω S := by
    have hsplit := finrank_map_add_finrank_inf_ker π S
    have hmap : S.map π = pairSpan (fun h => Ak *ᵥ (P *ᵥ x h)) (fun h => Bk *ᵥ (Q *ᵥ y h)) :=
      (pairSpan_mulVec Ak Bk _ _).symm
    have h3 : finrank Ω ↥(T ⊓ S) ≤ finrank Ω ↥(S ⊓ LinearMap.ker π) :=
      Submodule.finrank_mono (le_inf inf_le_right (inf_le_left.trans hTker))
    have h4 : ρ ≤ finrank Ω (S.map π) := by rw [hmap]; exact hρ
    omega
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq T S
  have h6 : finrank Ω ↥(T ⊔ S) ≤ finrank Ω ↥(T ⊔ Lsp) := Submodule.finrank_mono (sup_le_sup_left hSL T)
  omega

end Group

end OpenTanuki.Additivity.ExplicitPair.StripBound
