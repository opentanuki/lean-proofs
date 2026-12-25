import OpenTanuki.Additivity.ExplicitPair.Parameters
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The explicit pair: the upper bound for each summand

A modification in mode 2 cancels core terms of one summand at the cost of no new terms. Let `L₂`
be any matrix from the base of mode 2 on the opposite side to the base of mode 2 on side `s`. By
the graph identity, every mixed slice `W^s_{2g}` is the combination `∑ b, V b g B_b + ∑ c, D_gc` of
the attachment matrices of attachment 2, up to the scale of the core. Hence the tensor of side `s`
equals the modified core `λ ∑ h, x s 0 h ⊗ x s 1 h ⊗ (x s 2 h + L₂ x (1 - s) 2 h)` plus the extra
slices, with the labels of attachment 2 shifted by `L₂ e_g`. A core term vanishes when
`L₂ x (1 - s) 2 h = -x s 2 h`. Over a field, if the opposite factors `x (1 - s) 2 h` for `h` in a
set `I` are linearly independent, one matrix `L₂` cancels all terms in `I`, and the summand has rank
at most `q - |I| + H`. For the explicit pair, thirteen independent factors give the bound
`53 - 13 + 2029 = 2069`.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix

variable {R : Type*} [CommRing R]

/-- A sum of pure tensors has rank at most the number of terms whose third factor is nonzero. -/
theorem tensorRank_sum_pure_le_filter {ι : Type*} [Fintype ι] {m n k : ℕ} (a : ι → Vec m R)
    (b : ι → Vec n R) (c : ι → Vec k R) [DecidablePred fun x => c x ≠ 0] :
    tensorRank (∑ x, Tensor.pure (a x) (b x) (c x)) ≤ (univ.filter fun x => c x ≠ 0).card := by
  have e : ∑ x ∈ univ.filter (fun x => c x ≠ 0), Tensor.pure (a x) (b x) (c x) =
      ∑ x, Tensor.pure (a x) (b x) (c x) := by
    refine Finset.sum_filter_of_ne fun x _ hx => ?_
    intro hc
    apply hx
    funext i j o
    simp [Tensor.pure, hc]
  rw [← e]
  exact tensorRank_le_iff.mpr (hasDecomposition_of_finsetSum _ a b c rfl)

namespace Params

variable {S : Shape} (P : Params S R) (L : Placement S R)

/-- The extra slices of attachment 2 on side `s` after the modification `L₂` in mode 2: the label
of `B_b` becomes `a_b - ∑ g, V b g L₂ e_g` and the label of `D_gc` becomes `a_gc - L₂ e_g`. -/
def modifiedSlices₂ (s : Fin 2) (L₂ : Matrix (Fin (S.n 2)) (Fin (S.n 2)) R) :
    Tensor S.dim₀ S.dim₁ S.dim₂ R :=
  (localTerms
    (fun b => (labelVec (labelB b) : Vec S.dim₂ R) - ∑ g, P.V 2 b g • S.base₂ (L₂ *ᵥ Pi.single g 1))
    (fun g c => (labelVec (labelD g c) : Vec S.dim₂ R) - S.base₂ (L₂ *ᵥ Pi.single g 1)) S.F₂
    (leftD S.base₀ (P.W₂ s) (localQ S.u₂ (S.n 1)) (P.V 2) P.M₂ S.F₂)
    (fun b => L.Φ₂ *ᵥ -P.M₂ b) (fun c => L.Φ₂ *ᵥ Pi.single c 1)).cycle

/-- The tensor of side `s` is a modified core plus modified extra slices. For every matrix `L₂`
in mode 2, it equals `λ ∑ h, x s 0 h ⊗ x s 1 h ⊗ (x s 2 h + L₂ x (1 - s) 2 h)` plus the extra
slices of attachments 0 and 1 and the modified extra slices of attachment 2. -/
theorem tensor_eq_modified (hc : L.Compatible) (s : Fin 2)
    (L₂ : Matrix (Fin (S.n 2)) (Fin (S.n 2)) R) :
    P.tensor L s = L.scale • ∑ h, Tensor.pure (S.base₀ (P.x s 0 h)) (S.base₁ (P.x s 1 h))
        (S.base₂ (P.x s 2 h + L₂ *ᵥ P.x (opp s) 2 h)) +
      P.slices₀ L s + P.slices₁ L s + P.modifiedSlices₂ L s L₂ := by
  have hg := localTerms_graph L.scale (fun g => S.base₂ (L₂ *ᵥ Pi.single g 1)) S.F₂
    (leftD S.base₀ (P.W₂ s) (localQ S.u₂ (S.n 1)) (P.V 2) P.M₂ S.F₂)
    (fun b => L.Φ₂ *ᵥ -P.M₂ b) (fun c => L.Φ₂ *ᵥ Pi.single c 1)
    (P.V 2) P.M₂ (fun h => P.x (opp s) 2 h) (fun h => S.base₀ (P.x s 0 h))
    (fun h => S.base₁ (P.x s 1 h)) (fun h => localQ S.u₂ (S.n 1) *ᵥ P.x s 1 h)
    (fun g c => by
      rw [show P.W₂ s = mixedSlice (fun h => P.x (opp s) 2 h) (fun h => P.x s 0 h)
          (fun h => P.x s 1 h) from rfl,
        leftD_mixedSlice S.base₀ (appendLeft.comp (appendLeft.comp appendLeft)) rfl])
    (fun b => by rw [Matrix.mulVec_neg, ← sum_smul_mulVec_single L.Φ₂ (P.M₂ b)])
    (fun h => by rw [sum_smul_mulVec_single, hc.2.2])
  have hE : ∀ h, ∑ g, P.x (opp s) 2 h g • S.base₂ (L₂ *ᵥ Pi.single g 1) =
      S.base₂ (L₂ *ᵥ P.x (opp s) 2 h) := fun h =>
    sum_smul_map_single ((appendLeft.comp (appendLeft.comp appendLeft)).comp L₂.mulVecLin) _
  have hmod : P.modifiedSlices₂ L s L₂ = P.slices₂ L s - L.scale • ∑ h,
      Tensor.pure (S.base₀ (P.x s 0 h)) (S.base₁ (P.x s 1 h)) (S.base₂ (L₂ *ᵥ P.x (opp s) 2 h)) := by
    unfold modifiedSlices₂ slices₂
    rw [localTerms_sub, hg, cycle_sub, cycle_smul, Tensor.cycle_sum]
    simp only [hE, Tensor.cycle_pure]
  have hcore : L.scale • ∑ h, Tensor.pure (S.base₀ (P.x s 0 h)) (S.base₁ (P.x s 1 h))
      (S.base₂ (P.x s 2 h + L₂ *ᵥ P.x (opp s) 2 h)) = L.scale • P.core s + L.scale • ∑ h,
      Tensor.pure (S.base₀ (P.x s 0 h)) (S.base₁ (P.x s 1 h)) (S.base₂ (L₂ *ᵥ P.x (opp s) 2 h)) := by
    simp only [core, base₂_eq, map_add, pure_add_right, Finset.sum_add_distrib, smul_add]
  rw [hmod, hcore]
  unfold tensor
  abel

/-- The rank of the tensor of side `s` is at most `H` plus the number of terms `h` with
`x s 2 h + L₂ x (1 - s) 2 h ≠ 0`, for every matrix `L₂` in mode 2. -/
theorem tensorRank_tensor_le_modified (hc : L.Compatible) (s : Fin 2)
    (L₂ : Matrix (Fin (S.n 2)) (Fin (S.n 2)) R)
    [DecidablePred fun h => P.x s 2 h + L₂ *ᵥ P.x (opp s) 2 h ≠ 0] :
    tensorRank (P.tensor L s) ≤
      (univ.filter fun h => P.x s 2 h + L₂ *ᵥ P.x (opp s) 2 h ≠ 0).card + S.extra := by
  classical
  rw [P.tensor_eq_modified L hc s L₂]
  refine (tensorRank_add_le _ _).trans ?_
  refine (Nat.add_le_add_right (tensorRank_add_le _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (tensorRank_add_le _ _) _) _).trans ?_
  have hcore : tensorRank (L.scale • ∑ h, Tensor.pure (S.base₀ (P.x s 0 h)) (S.base₁ (P.x s 1 h))
      (S.base₂ (P.x s 2 h + L₂ *ᵥ P.x (opp s) 2 h))) ≤
      (univ.filter fun h => P.x s 2 h + L₂ *ᵥ P.x (opp s) 2 h ≠ 0).card := by
    refine (tensorRank_smul_le _ _).trans ((tensorRank_sum_pure_le_filter _ _ _).trans ?_)
    refine Finset.card_le_card fun h hh => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    intro hz
    apply hh
    rw [hz, base₂_eq, map_zero, map_zero, map_zero]
  have h₀ : tensorRank (P.slices₀ L s) ≤ S.labels₀ := by
    simpa [slices₀] using tensorRank_localTerms_le _ _ _ _ _ _
  have h₁ : tensorRank (P.slices₁ L s) ≤ S.labels₁ := by
    simpa [slices₁] using tensorRank_localTerms_le _ _ _ _ _ _
  have h₂ : tensorRank (P.modifiedSlices₂ L s L₂) ≤ S.labels₂ := by
    simpa [modifiedSlices₂] using tensorRank_localTerms_le _ _ _ _ _ _
  simp only [Shape.extra]
  omega

end Params

/-- Over a field, a linearly independent family of vectors indexed by a set `I` can be sent to
any prescribed vectors by one matrix. -/
theorem exists_matrix_mulVec_eq {F : Type*} [Field F] {n q : ℕ} (I : Finset (Fin q))
    (y w : Fin q → Vec n F) (hI : LinearIndependent F fun h : I => y h) :
    ∃ L₂ : Matrix (Fin n) (Fin n) F, ∀ h ∈ I, L₂ *ᵥ y h = w h := by
  let f₀ : Submodule.span F (Set.range fun h : I => y h) →ₗ[F] Vec n F :=
    Finsupp.linearCombination F (fun h : I => w h) ∘ₗ hI.repr
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f₀
  refine ⟨LinearMap.toMatrix' g, fun h hh => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  have hmem : y h ∈ Submodule.span F (Set.range fun h : I => y h) :=
    Submodule.subset_span ⟨⟨h, hh⟩, rfl⟩
  have e := LinearMap.congr_fun hg ⟨y h, hmem⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at e
  rw [e]
  simp [f₀, hI.repr_eq_single ⟨h, hh⟩ ⟨y h, hmem⟩ rfl]

namespace Params

variable {S : Shape} {F : Type*} [Field F] (P : Params S F) (L : Placement S F)

/-- The upper bound for one summand. Let `I` be a set of terms whose opposite factors
`x (1 - s) 2 h` in mode 2 are linearly independent. Then the tensor of side `s` has rank at most
`q - |I| + H`. -/
theorem tensorRank_tensor_le_of_linearIndependent (hc : L.Compatible) (s : Fin 2)
    (I : Finset (Fin S.q)) (hI : LinearIndependent F fun h : I => P.x (opp s) 2 h) :
    tensorRank (P.tensor L s) ≤ S.q - I.card + S.extra := by
  classical
  obtain ⟨L₂, hL₂⟩ := exists_matrix_mulVec_eq I (fun h => P.x (opp s) 2 h)
    (fun h => -P.x s 2 h) hI
  refine (P.tensorRank_tensor_le_modified L hc s L₂).trans (Nat.add_le_add_right ?_ _)
  have hsub : (univ.filter fun h => P.x s 2 h + L₂ *ᵥ P.x (opp s) 2 h ≠ 0) ⊆ univ \ I := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hI'
    rw [hL₂ h hI', add_neg_cancel] at hh
    exact hh rfl
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]

end Params

/-- The bound `2069` for arbitrary parameters of the shape of the explicit pair, conditional on
an independence hypothesis. Let `F` be a field, let `P` be any parameters over `F` of the shape of
the explicit pair, and place them by the integral placement. Suppose that, for a set `I` of
thirteen terms, the opposite factors `x (1 - s) 2 h` with `h ∈ I` are linearly independent. Then
the tensor of side `s` has rank at most `53 - 13 + 2029 = 2069`. The theorem does not discharge
the hypothesis; `explicitTensor_tensorRank_le_2069` does so for the integer tensors over every
field of characteristic zero. -/
theorem tensorRank_explicitShape_le_2069 {F : Type*} [Field F] (P : Params explicitShape F)
    (s : Fin 2) (I : Finset (Fin explicitShape.q)) (hcard : I.card = 13)
    (hI : LinearIndependent F fun h : I => P.x (opp s) 2 h) :
    tensorRank (P.tensor (explicitPlacement F) s) ≤ 2069 := by
  have h := P.tensorRank_tensor_le_of_linearIndependent (explicitPlacement F)
    (explicitShape.adjPlacement_compatible F) s I hI
  rw [hcard, explicitShape_extra] at h
  exact h

end OpenTanuki.Additivity.ExplicitPair
