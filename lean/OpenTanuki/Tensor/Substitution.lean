import OpenTanuki.Tensor.Flattening
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The substitution method. A linear map `P` on the first mode that kills the first factor
of `q` terms of a decomposition removes those terms, so the rank of `P T` is at most the
length minus `q`. If `T` is concise in the first mode, the first factors of any decomposition
span `F^m`, and `q ≤ m` of them are linearly independent. The quotient by their span is a
surjective `P : F^m → F^(m - q)`, and `tensorRank T ≥ q + tensorRank (P T)`. A lower bound
on `P T` for every surjective `P` then bounds `T`. The other modes follow by cycling. -/

namespace OpenTanuki

open Finset Matrix

variable {m n k m' r : ℕ}

section Ring

variable {R : Type*} [CommRing R]

/-- A sum of pure tensors over a finite set gives a decomposition with that many terms. -/
theorem hasDecomposition_of_finsetSum {ι : Type*} (s : Finset ι) (a : ι → Vec m R)
    (b : ι → Vec n R) (c : ι → Vec k R) {T : Tensor m n k R}
    (h : T = ∑ t ∈ s, Tensor.pure (a t) (b t) (c t)) : HasDecomposition T s.card := by
  let e := s.equivFin
  refine ⟨Decomposition.ofEq (fun t => a (e.symm t)) (fun t => b (e.symm t))
    (fun t => c (e.symm t)) ?_⟩
  rw [h, ← Finset.sum_coe_sort s]
  exact (Equiv.sum_comp e.symm (fun x => Tensor.pure (a x) (b x) (c x))).symm

/-- Terms whose first factor is killed by `P` vanish from `P T`. -/
theorem tensorRank_mapFirst_add_card_le {T : Tensor m n k R} (d : Decomposition T r)
    (P : Matrix (Fin m') (Fin m) R) [DecidablePred fun t => P *ᵥ d.a t = 0] :
    tensorRank (Tensor.mapFirst P T) + (univ.filter fun t => P *ᵥ d.a t = 0).card ≤ r := by
  set K := univ.filter fun t => P *ᵥ d.a t = 0
  have h : Tensor.mapFirst P T = ∑ t ∈ Kᶜ, Tensor.pure (P *ᵥ d.a t) (d.b t) (d.c t) := by
    conv_lhs => rw [d.eq_sum]
    rw [Tensor.mapFirst_sum]
    simp only [Tensor.mapFirst_pure]
    rw [← Finset.sum_compl_add_sum K, add_eq_left]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [(Finset.mem_filter.mp ht).2]
    funext i j o
    simp [Tensor.pure]
  have hr := tensorRank_le_iff.mpr (hasDecomposition_of_finsetSum Kᶜ _ _ _ h)
  rw [Finset.card_compl, Fintype.card_fin] at hr
  have hK : K.card ≤ r := by simpa using Finset.card_le_univ K
  omega

end Ring

section Field

variable {F : Type*} [Field F]

/-- The columns of the first flattening lie in the span of the first factors of any
decomposition. -/
theorem range_flatFirst_le_span {T : Tensor m n k F} (d : Decomposition T r) :
    LinearMap.range T.flatFirst.mulVecLin ≤ Submodule.span F (Set.range d.a) := by
  rw [Matrix.range_mulVecLin, Submodule.span_le]
  rintro _ ⟨jo, rfl⟩
  have e : T.flatFirst.col jo = ∑ t, (d.b t jo.1 * d.c t jo.2) • d.a t := by
    funext i
    simp only [Matrix.col_apply, Tensor.flatFirst, d.coefficients, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [SetLike.mem_coe, e]
  exact Submodule.sum_mem _ fun t _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

/-- For linearly independent first factors `d.a ∘ τ`, the quotient by their span is a
surjective `P` with `tensorRank (P T) + q ≤ r`. -/
theorem exists_mapFirst_of_linearIndependent {T : Tensor m n k F} (d : Decomposition T r)
    {q : ℕ} (τ : Fin q → Fin r) (hτ : Function.Injective τ)
    (hli : LinearIndependent F (d.a ∘ τ)) :
    ∃ P : Matrix (Fin (m - q)) (Fin m) F, P.rank = m - q ∧
      tensorRank (Tensor.mapFirst P T) + q ≤ r := by
  classical
  let W := Submodule.span F (Set.range (d.a ∘ τ))
  have hW : Module.finrank F W = q := by simpa using finrank_span_eq_card hli
  have hquot : Module.finrank F ((Fin m → F) ⧸ W) = m - q := by
    have h₁ := W.finrank_quotient_add_finrank
    have h₂ : Module.finrank F (Vec m F) = m := Module.finrank_fin_fun F
    rw [hW] at h₁
    exact Nat.eq_sub_of_add_eq (h₁.trans h₂)
  let B := Module.finBasisOfFinrankEq F ((Fin m → F) ⧸ W) hquot
  let L : (Fin m → F) →ₗ[F] (Fin (m - q) → F) := B.equivFun.toLinearMap ∘ₗ W.mkQ
  have hsurj : Function.Surjective L :=
    B.equivFun.surjective.comp (Submodule.mkQ_surjective W)
  refine ⟨LinearMap.toMatrix' L, ?_, ?_⟩
  · rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', LinearMap.range_eq_top.mpr hsurj,
      finrank_top, Module.finrank_fin_fun]
  · have hkill : ∀ i, LinearMap.toMatrix' L *ᵥ d.a (τ i) = 0 := by
      intro i
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      simp only [L, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
      have hmem : d.a (τ i) ∈ W := Submodule.subset_span ⟨i, rfl⟩
      rw [(Submodule.Quotient.mk_eq_zero W).mpr hmem, map_zero]
    have h := tensorRank_mapFirst_add_card_le d (LinearMap.toMatrix' L)
    have himage : univ.image τ ⊆ univ.filter fun t => LinearMap.toMatrix' L *ᵥ d.a t = 0 := by
      intro t ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkill i⟩
    have hcard := Finset.card_le_card himage
    rw [Finset.card_image_of_injective _ hτ, Finset.card_univ, Fintype.card_fin] at hcard
    omega

/-- The substitution method in the first mode. If `T` is concise in the first mode, then for
every `q ≤ m` some surjective `P : F^m → F^(m - q)` has `tensorRank (P T) + q ≤ tensorRank T`. -/
theorem exists_substitution_first (T : Tensor m n k F) (hT : T.flatFirst.rank = m) {q : ℕ}
    (hq : q ≤ m) : ∃ P : Matrix (Fin (m - q)) (Fin m) F, P.rank = m - q ∧
      tensorRank (Tensor.mapFirst P T) + q ≤ tensorRank T := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  have hspan : Submodule.span F (Set.range d.a) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    have h := Submodule.finrank_mono (range_flatFirst_le_span d)
    unfold Matrix.rank at hT
    have h₂ : Module.finrank F (Vec m F) = m := Module.finrank_fin_fun F
    rw [h₂]
    exact (le_of_eq hT.symm).trans h
  obtain ⟨κ, ι, hι, hsp, hli⟩ := exists_linearIndependent' F d.a
  have : Finite κ := Finite.of_injective ι hι
  let _ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = m := by
    rw [← finrank_span_eq_card hli, hsp, hspan, finrank_top, Module.finrank_fin_fun]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin q) (β := κ) (by simpa [hκ] using hq)
  exact exists_mapFirst_of_linearIndependent d (ι ∘ e) (hι.comp e.injective) (hli.comp e e.injective)

/-- The substitution method in the second mode. -/
theorem exists_substitution_second (T : Tensor m n k F) (hT : T.flatSecond.rank = n) {q : ℕ}
    (hq : q ≤ n) : ∃ P : Matrix (Fin (n - q)) (Fin n) F, P.rank = n - q ∧
      tensorRank (Tensor.mapSecond P T) + q ≤ tensorRank T := by
  obtain ⟨P, hP, h⟩ := exists_substitution_first T.cycle hT hq
  refine ⟨P, hP, ?_⟩
  have e : Tensor.mapSecond P T = (Tensor.mapFirst P T.cycle).cycle.cycle := by
    funext i j o
    rfl
  simpa [e] using h

/-- The substitution method in the third mode. -/
theorem exists_substitution_third (T : Tensor m n k F) (hT : T.flatThird.rank = k) {q : ℕ}
    (hq : q ≤ k) : ∃ P : Matrix (Fin (k - q)) (Fin k) F, P.rank = k - q ∧
      tensorRank (Tensor.mapThird P T) + q ≤ tensorRank T := by
  obtain ⟨P, hP, h⟩ := exists_substitution_first T.cycle.cycle hT hq
  refine ⟨P, hP, ?_⟩
  have e : Tensor.mapThird P T = (Tensor.mapFirst P T.cycle.cycle).cycle := by
    funext i j o
    rfl
  simpa [e] using h

end Field

end OpenTanuki
