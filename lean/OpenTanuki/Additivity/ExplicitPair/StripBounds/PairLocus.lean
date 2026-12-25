import OpenTanuki.Additivity.ExplicitPair.StripBounds.PairSpan
import OpenTanuki.Algebra.CoordinateDerivations
import Mathlib.FieldTheory.FinTrdeg

/-!
# Strip bounds: the locus of pairs whose product lies in a span

Let `E ⊆ L` be fields of characteristic zero such that `L` has finite transcendence degree over
`E`. Let `S` be a space of `a × b` matrices over `L` of dimension `r`, spanned by matrices with
entries in `E`. Let `v ∈ L^a` and `w ∈ L^b` satisfy `v wᵀ ∈ S`, and let `t` be the
transcendence degree over `E` of the coordinates of `v` and `w`. The main result is
`t + ⌈(ab - r) / max(a, b)⌉ ≤ a + b` (`trdeg_add_ceilDiv_le`). In other words, the pairs whose
product lies in `S` form a locus of codimension at least `⌈(ab - r) / max(a, b)⌉`, also when one
of the two vectors is zero.

The proof uses derivations. Let `D_j` be finitely many `E`-linear derivations of `L`, applied to
vectors and matrices entrywise. Since `S` is spanned by matrices with entries in `E`, each `D_j`
maps `S` into itself (`map_mem_span`). Let `m` be the dimension of the span of the vectors
`D_j v`, and let `e` be the dimension of the space `W` of vectors `β` with `v βᵀ ∈ S`. The span of
the vectors `(D_j v, D_j w)` has dimension at most `m + e`, because Leibniz's rule puts the
second part of every combination with vanishing first part into `W`. Suppose `v ≠ 0`. By
Leibniz's rule again, the product of every vector of the span of `v` and the `D_j v` with every
vector of `W` lies in `S + v Lᵇ`, and a count of dimensions gives `m e ≤ r`
(`finrank_mul_finrank_le`). Then `ab - r ≤ ab - m e = b (a - m) + m (b - e)`, which is at most
`max(a, b) (a + b - m - e)` (`rank_add_ceilDiv_le`). Finally, the coordinate derivations of a
transcendence basis of `L` over `E` give a matrix of derivatives whose rank is at least `t`.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki.Additivity.ExplicitPair.ProfileCheck

variable {L : Type*} [Field L] {a b : ℕ}

/-- The counting lemma. Let `S` be a space of `a × b` matrices, let `v ≠ 0` lie in a subspace
`U` of `L^a`, and let `W` be a space of vectors `β` with `v βᵀ ∈ S`. If `τ βᵀ ∈ S + v Lᵇ` for
all `τ ∈ U` and `β ∈ W`, then `dim U · dim W ≤ dim S`. For a basis `v, τ_1, …, τ_d` of `U`, the
map `(β_0, …, β_d) ↦ v β_0ᵀ + ∑ τ_i β_iᵀ` on `W^{d+1}` is injective, and its image `B` satisfies
`B + v Lᵇ ⊆ S + v Lᵇ` and `B ∩ v Lᵇ ⊆ S ∩ v Lᵇ`. -/
theorem finrank_mul_finrank_le {S : Submodule L (Matrix (Fin a) (Fin b) L)} {v : Fin a → L}
    (hv : v ≠ 0) (U : Submodule L (Fin a → L)) (hvU : v ∈ U) (W : Submodule L (Fin b → L))
    (hW : ∀ β ∈ W, vecMulVec v β ∈ S)
    (hUW : ∀ τ ∈ U, ∀ β ∈ W, vecMulVec τ β ∈ S ⊔ LinearMap.range (leftMul (b := b) v)) :
    finrank L U * finrank L W ≤ finrank L S := by
  classical
  set V := LinearMap.range (leftMul (b := b) v)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (L ∙ v)
  set U' := U ⊓ C
  have hvC : v ∉ C := fun h => hv (by
    have : v ∈ (L ∙ v) ⊓ C := ⟨Submodule.mem_span_singleton_self v, h⟩
    rwa [hC.inf_eq_bot, Submodule.mem_bot] at this)
  have hdim : finrank L U = finrank L U' + 1 := by
    have hsup : (L ∙ v) ⊔ U' = U := by
      have := sup_inf_assoc_of_le C ((Submodule.span_singleton_le_iff_mem v U).mpr hvU)
      rw [hC.sup_eq_top, top_inf_eq] at this
      rw [show U' = C ⊓ U from inf_comm _ _]
      exact this.symm
    have hinf : (L ∙ v) ⊓ U' = ⊥ :=
      eq_bot_iff.mpr fun x hx => by
        rw [← hC.inf_eq_bot]
        exact ⟨hx.1, hx.2.2⟩
    have := Submodule.finrank_sup_add_finrank_inf_eq (L ∙ v) U'
    rw [hsup, hinf, finrank_bot, finrank_span_singleton hv] at this
    omega
  set d₁ := finrank L U'
  let τ' : Fin d₁ → Fin a → L := fun i => (Module.finBasis L U' i : Fin a → L)
  have hτ'U : ∀ i, τ' i ∈ U' := fun i => (Module.finBasis L U' i).2
  let τ : Fin (d₁ + 1) → Fin a → L := Fin.cons v τ'
  have hτ : LinearIndependent L τ := by
    refine linearIndependent_finCons.mpr ⟨?_, fun h => hvC ?_⟩
    · exact (Module.finBasis L U').linearIndependent.map' U'.subtype (Submodule.ker_subtype _)
    · refine (Submodule.span_le.mpr ?_) h
      rintro _ ⟨i, rfl⟩
      exact (hτ'U i).2
  have hτU : ∀ i, τ i ∈ U := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hvU
    · exact (hτ'U j).1
  let Φ : (Fin (d₁ + 1) → W) →ₗ[L] Matrix (Fin a) (Fin b) L :=
    ∑ i, (leftMul (τ i)).comp (W.subtype.comp (LinearMap.proj i))
  have hΦ : ∀ β, Φ β = ∑ i, vecMulVec (τ i) (β i : Fin b → L) := by
    intro β
    simp [Φ]
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro β hβ
    rw [LinearMap.mem_ker, hΦ] at hβ
    have := eq_zero_of_sum_vecMulVec_eq_zero hτ hβ
    rw [Submodule.mem_bot]
    funext i
    exact Subtype.ext (this i)
  have hrange : finrank L (LinearMap.range Φ) = (d₁ + 1) * finrank L W := by
    rw [LinearMap.finrank_range_of_inj hΦinj, Module.finrank_pi_fintype]
    simp
  have hsup : LinearMap.range Φ ⊔ V ≤ S ⊔ V := by
    refine sup_le ?_ le_sup_right
    rintro _ ⟨β, rfl⟩
    rw [hΦ]
    exact Submodule.sum_mem _ fun i _ => hUW _ (hτU i) _ (β i).2
  have hinf : LinearMap.range Φ ⊓ V ≤ S ⊓ V := by
    rintro _ ⟨⟨β, rfl⟩, ⟨γ, hγ⟩⟩
    refine ⟨?_, ⟨γ, hγ⟩⟩
    rw [leftMul_apply] at hγ
    let β'' : Fin (d₁ + 1) → Fin b → L := fun i => (β i : Fin b → L) - if i = 0 then γ else 0
    have h0 : ∑ i, vecMulVec (τ i) (β'' i) = 0 := by
      have hite : ∑ i, vecMulVec (τ i) (if i = 0 then γ else 0) = vecMulVec v γ := by
        rw [Fin.sum_univ_succ]
        simp [τ, Fin.succ_ne_zero]
      have : ∑ i, vecMulVec (τ i) (β'' i) = Φ β - vecMulVec v γ := by
        rw [hΦ]
        simp only [β'', vecMulVec_sub, Finset.sum_sub_distrib, hite]
      rw [this, hγ, sub_self]
    have hz := eq_zero_of_sum_vecMulVec_eq_zero hτ h0
    have hΦβ : Φ β = vecMulVec v (β 0 : Fin b → L) := by
      rw [hΦ, Fin.sum_univ_succ]
      have : ∀ j : Fin d₁, (β j.succ : Fin b → L) = 0 := by
        intro j
        have := hz j.succ
        simpa [β'', Fin.succ_ne_zero] using this
      simp [this, τ]
    rw [hΦβ]
    exact hW _ (β 0).2
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range Φ) V
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq S V
  have h3 := Submodule.finrank_mono hsup
  have h4 := Submodule.finrank_mono hinf
  rw [hdim]
  omega

/-- Leibniz rule for a derivation applied entrywise to `v wᵀ`. -/
theorem map_vecMulVec {E : Type*} [Field E] [Algebra E L] (D : Derivation E L L)
    (v : Fin a → L) (w : Fin b → L) :
    (vecMulVec v w).map D = vecMulVec (fun i => D (v i)) w + vecMulVec v (fun j => D (w j)) := by
  ext i j
  simp only [Matrix.map_apply, vecMulVec_apply, Matrix.add_apply, Derivation.leibniz, smul_eq_mul]
  ring

/-- The locus bound for derivations. Let `D_j`, `j ∈ σ`, be finitely many `E`-linear derivations
of `L` that map the space `S` of `a × b` matrices into itself entrywise, and let `v wᵀ ∈ S`.
Then the rank of the matrix `(D_j u_i)`, where `u` lists the coordinates of `v` and `w`, plus
`⌈(ab - dim S) / max(a, b)⌉` is at most `a + b`. -/
theorem rank_add_ceilDiv_le {E : Type*} [Field E] [Algebra E L] {σ : Type*} [Fintype σ]
    (D : σ → Derivation E L L) (S : Submodule L (Matrix (Fin a) (Fin b) L))
    (hS : ∀ j, ∀ M ∈ S, M.map (D j) ∈ S) (v : Fin a → L) (w : Fin b → L)
    (hvw : vecMulVec v w ∈ S) :
    (Matrix.of fun (i : Fin a ⊕ Fin b) (j : σ) => D j (Sum.elim v w i)).rank +
      ceilDiv (a * b - finrank L S) (max a b) ≤ a + b := by
  classical
  set M := Matrix.of fun (i : Fin a ⊕ Fin b) (j : σ) => D j (Sum.elim v w i)
  let cols : σ → (Fin a ⊕ Fin b → L) := fun j i => D j (Sum.elim v w i)
  set T := Submodule.span L (Set.range cols)
  have hrank : M.rank = finrank L T := M.rank_eq_finrank_span_cols
  have hcol : ∀ j, cols j = Sum.elim (fun i => D j (v i)) (fun i => D j (w i)) := by
    intro j
    funext i
    cases i <;> rfl
  let π₁ : (Fin a ⊕ Fin b → L) →ₗ[L] (Fin a → L) := LinearMap.funLeft L L Sum.inl
  let π₂ : (Fin a ⊕ Fin b → L) →ₗ[L] (Fin b → L) := LinearMap.funLeft L L Sum.inr
  let Ψ : (Fin a ⊕ Fin b → L) →ₗ[L] Matrix (Fin a) (Fin b) L :=
    (vecMulVecBilin L L).flip w ∘ₗ π₁ + leftMul v ∘ₗ π₂
  have hΨ : ∀ f, Ψ f = vecMulVec (f ∘ Sum.inl) w + vecMulVec v (f ∘ Sum.inr) := fun f => rfl
  have hT : T ≤ S.comap Ψ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change Ψ (cols j) ∈ S
    rw [hΨ, hcol]
    have := hS j _ hvw
    rwa [map_vecMulVec] at this
  set W := S.comap (leftMul (b := b) v)
  set Tv := T.map π₁
  have hker : finrank L T ≤ finrank L Tv + finrank L W := by
    let K := LinearMap.ker (π₁.domRestrict T)
    have h : finrank L Tv + finrank L K = finrank L T := by
      rw [show Tv = LinearMap.range (π₁.domRestrict T) from (LinearMap.range_domRestrict T π₁).symm]
      exact LinearMap.finrank_range_add_finrank_ker _
    let g : K →ₗ[L] W :=
      LinearMap.codRestrict W (π₂ ∘ₗ T.subtype ∘ₗ K.subtype) (by
        intro f
        have hf := f.2
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hf
        have := hT (f : T).2
        rw [Submodule.mem_comap, hΨ] at this
        have h0 : ((f : T) : Fin a ⊕ Fin b → L) ∘ Sum.inl = 0 := hf
        rw [h0, zero_vecMulVec, zero_add] at this
        exact this)
    have hg : Function.Injective g := by
      intro f₁ f₂ hf
      have h2 : ((f₁ : T) : Fin a ⊕ Fin b → L) ∘ Sum.inr =
          ((f₂ : T) : Fin a ⊕ Fin b → L) ∘ Sum.inr :=
        congrArg Subtype.val hf
      have h1 := f₁.2
      have h1b := f₂.2
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at h1 h1b
      have h1' : ((f₁ : T) : Fin a ⊕ Fin b → L) ∘ Sum.inl = 0 := h1
      have h1b' : ((f₂ : T) : Fin a ⊕ Fin b → L) ∘ Sum.inl = 0 := h1b
      refine Subtype.ext (Subtype.ext (funext fun i => ?_))
      cases i with
      | inl i => exact (congrFun h1' i).trans (congrFun h1b' i).symm
      | inr i => exact congrFun h2 i
    have := LinearMap.finrank_le_finrank_of_injective hg
    omega
  have hWb : finrank L W ≤ b := (Submodule.finrank_le W).trans (by simp)
  have hTvgen : Tv = Submodule.span L (Set.range fun j => fun i => D j (v i)) := by
    change (Submodule.span L (Set.range cols)).map π₁ = _
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  by_cases hv : v = 0
  · have hTv : Tv = ⊥ := by
      rw [hTvgen, Submodule.span_eq_bot]
      rintro _ ⟨j, rfl⟩
      funext i
      simp [hv]
    rw [hTv, finrank_bot] at hker
    have hc : ceilDiv (a * b - finrank L S) (max a b) ≤ a := by
      rcases Nat.eq_zero_or_pos (max a b) with h0 | h0
      · simp [ceilDiv, h0]
      · refine ceilDiv_le_of_le_mul h0 ?_
        calc a * b - finrank L S ≤ a * b := Nat.sub_le _ _
          _ ≤ max a b * a := by
            rw [mul_comm]
            exact Nat.mul_le_mul_right _ (le_max_right a b)
    omega
  · set V := LinearMap.range (leftMul (b := b) v)
    let G : Submodule L (Fin a → L) :=
      { carrier := {τ | ∀ β ∈ W, vecMulVec τ β ∈ S ⊔ V}
        add_mem' := fun h1 h2 β hβ => by
          rw [add_vecMulVec]
          exact add_mem (h1 β hβ) (h2 β hβ)
        zero_mem' := fun β _ => by
          rw [zero_vecMulVec]
          exact zero_mem _
        smul_mem' := fun c τ h β hβ => by
          rw [smul_vecMulVec]
          exact Submodule.smul_mem _ c (h β hβ) }
    have hvG : v ∈ G := fun β hβ => Submodule.mem_sup_left hβ
    have hTvG : Tv ≤ G := by
      rw [hTvgen, Submodule.span_le]
      rintro _ ⟨j, rfl⟩ β hβ
      have h1 : vecMulVec (fun i => D j (v i)) β =
          (vecMulVec v β).map (D j) - vecMulVec v (fun i => D j (β i)) := by
        rw [map_vecMulVec, add_sub_cancel_right]
      rw [h1]
      exact sub_mem (Submodule.mem_sup_left (hS j _ hβ))
        (Submodule.mem_sup_right ⟨_, rfl⟩)
    set U := Tv ⊔ (L ∙ v)
    have hUG : U ≤ G := sup_le hTvG ((Submodule.span_singleton_le_iff_mem v G).mpr hvG)
    have hcount := finrank_mul_finrank_le hv U
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)) W (fun β hβ => hβ)
      (fun τ hτ β hβ => hUG hτ β hβ)
    have hTvU : finrank L Tv ≤ finrank L U := Submodule.finrank_mono le_sup_left
    have hTva : finrank L Tv ≤ a := (Submodule.finrank_le Tv).trans (by simp)
    have ha : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h
        exact absurd (funext fun i => i.elim0) hv
      · exact h
    have hn : 0 < max a b := lt_of_lt_of_le ha (le_max_left a b)
    set m := finrank L Tv
    set e := finrank L W
    have hme : m * e ≤ finrank L S :=
      (Nat.mul_le_mul_right e hTvU).trans hcount
    have hc : ceilDiv (a * b - finrank L S) (max a b) ≤ a + b - m - e := by
      refine ceilDiv_le_of_le_mul hn ?_
      obtain ⟨α, hα⟩ : ∃ α, a = m + α := ⟨a - m, by omega⟩
      obtain ⟨β, hβ⟩ : ∃ β, b = e + β := ⟨b - e, by omega⟩
      have h1 : m + α ≤ max a b := hα ▸ le_max_left a b
      have h2 : e + β ≤ max a b := hβ ▸ le_max_right a b
      have h3 : (e + β) * α ≤ max a b * α := Nat.mul_le_mul_right α h2
      have h4 : (m + α) * β ≤ max a b * β := Nat.mul_le_mul_right β h1
      have h5 : a + b - m - e = α + β := by omega
      rw [h5]
      have h6 : a * b = m * e + (m * β + α * e + α * β) := by rw [hα, hβ]; ring
      have h7 : max a b * (α + β) = max a b * α + max a b * β := by ring
      rw [h7]
      have : (e + β) * α + (m + α) * β ≥ m * β + α * e + α * β := by nlinarith
      omega
    omega


/-- Spans of matrices with entries in `E` are stable under `E`-derivations applied entrywise. -/
theorem map_mem_span {E : Type*} [Field E] [Algebra E L] (D : Derivation E L L)
    (G : Set (Matrix (Fin a) (Fin b) L))
    (hG : ∀ M ∈ G, ∀ i j, M i j ∈ Set.range (algebraMap E L))
    {M : Matrix (Fin a) (Fin b) L} (hM : M ∈ Submodule.span L G) :
    M.map D ∈ Submodule.span L G := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    have : x.map D = 0 := by
      ext i j
      obtain ⟨e, he⟩ := hG x hx i j
      simp [← he]
    rw [this]
    exact zero_mem _
  | zero =>
    have : (0 : Matrix (Fin a) (Fin b) L).map D = 0 := by
      ext i j
      simp
    rw [this]
    exact zero_mem _
  | add x y _ _ hx hy =>
    have : (x + y).map D = x.map D + y.map D := by
      ext i j
      simp
    rw [this]
    exact add_mem hx hy
  | smul c x hx' hx =>
    have : (c • x).map D = c • x.map D + D c • x := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
        Derivation.leibniz]
      ring
    rw [this]
    exact add_mem (Submodule.smul_mem _ c hx) (Submodule.smul_mem _ _ hx')

/-- The locus bound. Let `E ⊆ L` be fields of characteristic zero such that `L` has finite
transcendence degree over `E`, and let `S` be the span of a set of `a × b` matrices with entries
in `E`. If `v wᵀ ∈ S`, then the transcendence degree over `E` of the coordinates of `v` and `w`,
plus `⌈(ab - dim S) / max(a, b)⌉`, is at most `a + b`. -/
theorem trdeg_add_ceilDiv_le {E : Type*} [Field E] [CharZero E] [Algebra E L] [FinTrdeg E L]
    (G : Set (Matrix (Fin a) (Fin b) L))
    (hG : ∀ M ∈ G, ∀ i j, M i j ∈ Set.range (algebraMap E L)) (v : Fin a → L) (w : Fin b → L)
    (hvw : vecMulVec v w ∈ Submodule.span L G) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range (Sum.elim v w))) +
      ((ceilDiv (a * b - finrank L (Submodule.span L G)) (max a b) : ℕ) : Cardinal) ≤
        ((a + b : ℕ) : Cardinal) := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis E L
  have hz : AlgebraicIndependent E ((↑) : s → L) := hs.1
  have halg : ∀ y : L, IsAlgebraic (IntermediateField.adjoin E (Set.range ((↑) : s → L))) y :=
    fun y => hs.isAlgebraic_field.isAlgebraic y
  have h1 := OpenTanuki.trdeg_adjoin_le_rank_algebraicDerivation hz halg (Sum.elim v w)
  have h2 := rank_add_ceilDiv_le (OpenTanuki.algebraicDerivation hz halg)
    (Submodule.span L G) (fun j M hM => map_mem_span _ G hG hM) v w hvw
  calc _ ≤ ((Matrix.of fun i j => OpenTanuki.algebraicDerivation hz halg j
          (Sum.elim v w i)).rank : Cardinal) +
        ((ceilDiv (a * b - finrank L (Submodule.span L G)) (max a b) : ℕ) : Cardinal) :=
        add_le_add_left h1 _
    _ = (((Matrix.of fun i j => OpenTanuki.algebraicDerivation hz halg j
          (Sum.elim v w i)).rank + ceilDiv (a * b - finrank L (Submodule.span L G)) (max a b) :
            ℕ) : Cardinal) := by push_cast; rfl
    _ ≤ _ := Nat.cast_le.mpr h2

end OpenTanuki.Additivity.ExplicitPair.StripBound
