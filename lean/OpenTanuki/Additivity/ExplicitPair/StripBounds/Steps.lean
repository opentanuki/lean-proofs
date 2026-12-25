import OpenTanuki.Additivity.ExplicitPair.StripBounds.PairSpan

/-!
# Strip bounds: seed and step inequalities

The strip recurrence bounds the dimension of a space of tensors through projections between
boxes of retained widths. This module proves the two facts of linear algebra behind its seeds
and its steps.

* Seed (`finrank_le_finrank_map_add`): a surjective linear map `f : V → V'` lowers the dimension
  of a subspace by at most `dim V - dim V'`. For the box projection from raw widths `b^raw` to
  widths `b`, a lower bound `J` on the raw dimension gives the start `J - ∏ b^raw_i + ∏ b_i`.
* Step (`finrank_map_add_le_of_injective`, `finrank_sliceMask_add_le`): let `T` be a space of
  tensors that contains, for each of `ℓ` mode-`0` coordinates, the tensors whose slice at that
  coordinate lies in a space `S` of matrices and whose other slices vanish. Let `T'` be the image
  of `T` with these `ℓ` slices removed. Then `dim T ≥ dim T' + ℓ dim S`.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module

variable {L : Type*} [Field L] {a b : ℕ}

/-- The seed inequality. A surjective linear map `f : V → V'` lowers the dimension of a subspace
`T` by at most `dim V - dim V'`. -/
theorem finrank_le_finrank_map_add {V V' : Type*} [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] [AddCommGroup V'] [Module L V'] [FiniteDimensional L V']
    (T : Submodule L V) (f : V →ₗ[L] V') (hf : Function.Surjective f) :
    finrank L T ≤ finrank L (T.map f) + (finrank L V - finrank L V') := by
  have h1 := finrank_map_add_finrank_inf_ker f T
  have h2 := Submodule.finrank_mono (inf_le_right : T ⊓ LinearMap.ker f ≤ _)
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at h3
  omega

/-- The step inequality. Let `Φ : W → V` be an injective linear map whose image lies in a
subspace `T` and in the kernel of a linear map `ρ`. Then `dim ρ(T) + dim W ≤ dim T`. -/
theorem finrank_map_add_le_of_injective {V V' W : Type*} [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] [AddCommGroup V'] [Module L V'] [AddCommGroup W] [Module L W]
    [FiniteDimensional L W] (T : Submodule L V) (ρ : V →ₗ[L] V') (Φ : W →ₗ[L] V)
    (hΦ : Function.Injective Φ) (hT : ∀ w, Φ w ∈ T) (hρ : ∀ w, ρ (Φ w) = 0) :
    finrank L (T.map ρ) + finrank L W ≤ finrank L T := by
  have h1 := finrank_map_add_finrank_inf_ker ρ T
  have h2 : LinearMap.range Φ ≤ T ⊓ LinearMap.ker ρ := by
    rintro _ ⟨w, rfl⟩
    exact ⟨hT w, hρ w⟩
  have h3 := Submodule.finrank_mono h2
  rw [LinearMap.finrank_range_of_inj hΦ] at h3
  omega

/-- The linear map that replaces the mode-`0` slices of a tensor outside `I` by zero. -/
def sliceMask {n₀ n₁ n₂ : ℕ} (I : Finset (Fin n₀)) :
    (Fin n₀ → Matrix (Fin n₁) (Fin n₂) L) →ₗ[L] (Fin n₀ → Matrix (Fin n₁) (Fin n₂) L) where
  toFun f i := if i ∈ I then f i else 0
  map_add' f g := by
    funext i
    by_cases hi : i ∈ I <;> simp [hi]
  map_smul' c f := by
    funext i
    by_cases hi : i ∈ I <;> simp [hi]

/-- The step in mode `0`. Let `T` be a space of tensors, let `X` be a set of mode-`0`
coordinates, and suppose that for each `x ∈ X` the tensors with slice `M ∈ S` at `x` and zero
slices elsewhere lie in `T`. Then the dimension of `T` is at least the dimension of its image with
the slices in `X` removed plus `|X| dim S`. -/
theorem finrank_sliceMask_add_le {n₀ n₁ n₂ : ℕ}
    (T : Submodule L (Fin n₀ → Matrix (Fin n₁) (Fin n₂) L)) (X : Finset (Fin n₀))
    (S : Submodule L (Matrix (Fin n₁) (Fin n₂) L))
    (hT : ∀ x ∈ X, ∀ M ∈ S, Pi.single x M ∈ T) :
    finrank L (T.map (sliceMask Xᶜ)) + X.card * finrank L S ≤ finrank L T := by
  classical
  let Φ : (X → S) →ₗ[L] (Fin n₀ → Matrix (Fin n₁) (Fin n₂) L) :=
    ∑ x : X, (LinearMap.single L (fun _ => Matrix (Fin n₁) (Fin n₂) L) (x : Fin n₀)).comp
      (S.subtype.comp (LinearMap.proj x))
  have hΦ : ∀ M, Φ M = ∑ x : X, Pi.single (x : Fin n₀) (M x : Matrix (Fin n₁) (Fin n₂) L) := by
    intro M
    simp [Φ]
  have hΦapp : ∀ M (i : Fin n₀), Φ M i = if h : i ∈ X then (M ⟨i, h⟩ : Matrix _ _ L) else 0 := by
    intro M i
    rw [hΦ, Finset.sum_apply]
    by_cases h : i ∈ X
    · rw [dite_eq_left h, Finset.sum_eq_single ⟨i, h⟩]
      · simp
      · intro y _ hy
        have : (y : Fin n₀) ≠ i := fun e => hy (Subtype.ext e)
        simp [this.symm]
      · simp
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun y _ => ?_
      have : i ≠ (y : Fin n₀) := fun e => h (e ▸ y.2)
      simp [this]
  have hinj : Function.Injective Φ := by
    intro M M' e
    funext x
    have := congrFun e x
    rw [hΦapp, hΦapp, dite_eq_left x.2, dite_eq_left x.2] at this
    exact Subtype.ext this
  have h := finrank_map_add_le_of_injective T (sliceMask Xᶜ) Φ hinj
    (fun M => by
      rw [hΦ]
      exact Submodule.sum_mem _ fun x _ => hT x x.2 _ (M x).2)
    (fun M => by
      funext i
      change (if i ∈ Xᶜ then Φ M i else 0) = 0
      by_cases hi : i ∈ X
      · simp [hi]
      · rw [ite_eq_left (Finset.mem_compl.mpr hi), hΦapp, dite_eq_right hi])
  rw [Module.finrank_pi_fintype] at h
  simpa [Finset.sum_const] using h

end OpenTanuki.Additivity.ExplicitPair.StripBound
