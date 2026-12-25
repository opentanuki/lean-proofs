import OpenTanuki.Additivity.ExplicitPair.Independence
import OpenTanuki.Additivity.ExplicitPair.IntegerPoint

/-!
# The explicit pair: reduction of the lower bound to the residual tensors

Let `H` be the number of extra slices of one side. For the tensor of side `s`, write `A_i` for the
base and auxiliary spaces of mode `i`. A residual tensor of side `s` is a tensor in
`A₀ ⊗ A₁ ⊗ A₂` of the form `C^s + ∑ z ⊗ᵢ B + ∑ z ⊗ᵢ D`: the core of side `s` plus, for every
attachment matrix of every mode `i`, the matrix multiplied in mode `i` by an arbitrary vector of
`A_i`. Substitution in all three modes reduces lower bounds to residual tensors.

- If every residual tensor of side `s` has rank at least `L`, then the tensor of side `s` has
  rank at least `H + L`.
- Under the same hypothesis on one side, the direct sum of the two tensors has rank at least
  `2H + L`: substitute all `2H` extra slices and restrict to that side.

Both need the extra slices of each mode to be linearly independent and the scale of the core to
be nonzero. For the explicit pair over a field of characteristic zero, both hold, by the leakage
argument and by the radix lemma at the integer parameters. Since `H = 2029`, a bound `L = 27` for
the residual tensors gives `R(T_s) ≥ 2056` and `R(T₁ ⊕ T₂) ≥ 4085`.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix

/-! ## Scaling the base of a modification -/

section Scaling

variable {K : Type*} [Field K] {a₀ a₁ a₂ s₀ s₁ s₂ : ℕ}

/-- Modifying a scaled base tensor `c T` is the same, up to the factor `c`, as modifying `T` with
the vectors divided by `c`. -/
theorem addSliceTerms_smul {c : K} (hc : c ≠ 0) (T : Tensor a₀ a₁ a₂ K) (M₀ : Tensor s₀ a₁ a₂ K)
    (M₁ : Tensor s₁ a₀ a₂ K) (M₂ : Tensor s₂ a₀ a₁ K) (z₀ : Fin s₀ → Vec a₀ K)
    (z₁ : Fin s₁ → Vec a₁ K) (z₂ : Fin s₂ → Vec a₂ K) :
    (c • T).addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂ =
      c • T.addSliceTerms M₀ M₁ M₂ (fun b => c⁻¹ • z₀ b) (fun b => c⁻¹ • z₁ b)
        (fun b => c⁻¹ • z₂ b) := by
  funext i j o
  simp only [Tensor.addSliceTerms, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  have e : ∀ x y : K, c * (c⁻¹ * x * y) = x * y := fun x y => by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  simp only [e]

end Scaling

/-! ## The reduction for general parameters -/

namespace Params

variable {S : Shape} {K : Type*} [Field K] (P : Params S K) (L : Placement S K)

/-- The residual tensor of side `s` with vectors `z₀`, `z₁`, `z₂`: the core of side `s`, padded
into `A₀ ⊗ A₁ ⊗ A₂`, plus `∑ ν, z_i ν ⊗ᵢ X_ν` for every attachment matrix `X_ν` of every mode `i`,
where `z_i ν` is a vector of `A_i`. -/
def residual (s : Fin 2) (z₀ : Fin S.labels₀ → Vec S.a₀ K) (z₁ : Fin S.labels₁ → Vec S.a₁ K)
    (z₂ : Fin S.labels₂ → Vec S.a₂ K) : Tensor S.a₀ S.a₁ S.a₂ K :=
  (P.baseCore s).addSliceTerms (P.attach₀ L s) (P.attach₁ L s) (P.attach₂ L s) z₀ z₁ z₂

/-- The extra slices of side `s` are linearly independent in each of the three modes. -/
def SlicesIndependent (s : Fin 2) : Prop :=
  LinearIndependent K (P.attach₀ L s) ∧ LinearIndependent K (P.attach₁ L s) ∧
    LinearIndependent K (P.attach₂ L s)

/-- The reduction for one summand. Let the placement avoid the labels and have a nonzero scale,
and let the extra slices of side `s` be linearly independent in each mode. If every residual
tensor of side `s` has rank at least `L`, then the tensor of side `s` has rank at least `H + L`,
where `H` is the number of extra slices of one side. -/
theorem add_le_tensorRank_tensor (s : Fin 2) (hL : L.AvoidsLabels) (hscale : L.scale ≠ 0)
    (hind : P.SlicesIndependent L s) {Lb : ℕ}
    (hres : ∀ z₀ z₁ z₂, Lb ≤ tensorRank (P.residual L s z₀ z₁ z₂)) :
    S.extra + Lb ≤ tensorRank (P.tensor L s) := by
  rw [P.tensorRank_tensor_eq_withSlices L hL s]
  have h := add_le_tensorRank_withSlices (L.scale • P.baseCore s) _ _ _ hind.1 hind.2.1 hind.2.2
    (L := Lb) fun z₀ z₁ z₂ => by
      rw [addSliceTerms_smul hscale, tensorRank_smul_eq hscale]
      exact hres _ _ _
  simpa only [Shape.extra] using h

/-- The reduction for the direct sum. Let the placement avoid the labels and have a nonzero scale,
and let the extra slices of both sides be linearly independent in each mode. If every residual
tensor of one side `s` has rank at least `L`, then the direct sum of the two tensors has rank at
least `2H + L`. -/
theorem add_le_tensorRank_directSum (s : Fin 2) (hL : L.AvoidsLabels) (hscale : L.scale ≠ 0)
    (hind : ∀ s', P.SlicesIndependent L s') {Lb : ℕ}
    (hres : ∀ z₀ z₁ z₂, Lb ≤ tensorRank (P.residual L s z₀ z₁ z₂)) :
    2 * S.extra + Lb ≤ tensorRank ((P.tensor L 0).directSum (P.tensor L 1)) := by
  refine le_trans ?_ (tensorRank_reindex_le _ (sumMap S.σ₀ S.σ₀) (sumMap S.σ₁ S.σ₁)
    (sumMap S.σ₂ S.σ₂))
  rw [P.directSum_reindex_eq_withSlices L hL]
  have hres' : ∀ z₀ z₁ z₂, Lb ≤ tensorRank ((L.scale • P.baseCore s).addSliceTerms
      (P.attach₀ L s) (P.attach₁ L s) (P.attach₂ L s) z₀ z₁ z₂) := fun z₀ z₁ z₂ => by
    rw [addSliceTerms_smul hscale, tensorRank_smul_eq hscale]
    exact hres _ _ _
  obtain ⟨h₀, h₁, h₂⟩ := hind 0
  obtain ⟨h₀', h₁', h₂'⟩ := hind 1
  have e : 2 * S.extra = S.labels₀ + S.labels₁ + S.labels₂ +
      (S.labels₀ + S.labels₁ + S.labels₂) := by
    simp only [Shape.extra]
    ring
  rw [e]
  fin_cases s
  · exact add_le_tensorRank_directSum_withSlices_left _ _ _ _ _ _ _ _ h₀ h₁ h₂ h₀' h₁' h₂' hres'
  · exact add_le_tensorRank_directSum_withSlices_right _ _ _ _ _ _ _ _ h₀ h₁ h₂ h₀' h₁' h₂' hres'

end Params

/-! ## The integral placement over a field of characteristic zero -/

/-- Over a field of characteristic zero, the scale `d₀ d₁` of the integral placement is nonzero. -/
theorem Shape.adjPlacement_scale_ne_zero (S : Shape) (K : Type*) [Field K] [CharZero K] :
    (S.adjPlacement K).scale ≠ 0 :=
  mul_ne_zero (headQ_det_ne_zero _) (headQ_det_ne_zero _)

/-! ## The explicit pair -/

namespace Explicit

/-- Each base width `n_i` is at most the first auxiliary width `t_i`. -/
theorem n_le_t (i : Fin 3) : explicitShape.n i ≤ explicitShape.t i := by
  fin_cases i <;> decide

/-- The signature entries of the explicit pair over a ring `K` are the powers `ζ_b^g` of the cast
nodes. -/
theorem explicitParamsIn_V (K : Type*) [Field K] (i : Fin 3) (b : Fin (explicitShape.t i))
    (g : Fin (explicitShape.n i)) :
    (explicitParamsIn K).V i b g = ((sigNode i b : ℕ) : K) ^ (g : ℕ) := by
  change Int.castRingHom K (((sigNode i b : ℕ) : ℤ) ^ (g : ℕ)) = _
  rw [map_pow, eq_intCast, Int.cast_natCast]

/-- Over a field of characteristic zero, the columns of each signature matrix
`V b g = ζ_b^g` are linearly independent. -/
theorem sig_injective (K : Type*) [Field K] [CharZero K] (i : Fin 3) :
    Function.Injective ((explicitParamsIn K).V i).mulVec := by
  refine (injective_iff_map_eq_zero ((explicitParamsIn K).V i).mulVecLin).mpr fun r hr => ?_
  set A : Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i)) K :=
    Matrix.vandermonde fun g => ((sigNode i (Fin.castLE (n_le_t i) g) : ℕ) : K)
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro g g' h
    have h' : sigNode i (Fin.castLE (n_le_t i) g) = sigNode i (Fin.castLE (n_le_t i) g') :=
      Nat.cast_injective h
    exact Fin.castLE_injective (n_le_t i) (Fin.ext (sigNode_injective i h'))
  refine Matrix.eq_zero_of_mulVec_eq_zero hA ?_
  funext g
  have := congrFun hr (Fin.castLE (n_le_t i) g)
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, explicitParamsIn_V,
    Pi.zero_apply] at this
  simp only [A, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
  exact this

/-- The entries of the matrices `M` of the explicit pair over a ring `K` are the cast integers
`M_bc`. -/
theorem explicitParamsIn_M (K : Type*) [Field K] :
    (∀ b c, (explicitParamsIn K).M₀ b c = (graphEntry 0 b c : K)) ∧
      (∀ b c, (explicitParamsIn K).M₁ b c = (graphEntry 1 b c : K)) ∧
      (∀ b c, (explicitParamsIn K).M₂ b c = (graphEntry 2 b c : K)) := by
  refine ⟨fun b c => ?_, fun b c => ?_, fun b c => ?_⟩ <;>
  · change Int.castRingHom K ((graphEntry _ b c : ℕ) : ℤ) = _
    rw [eq_intCast, Int.cast_natCast]

/-- Over a field of characteristic zero, every entry of the matrices `M` is nonzero. -/
theorem graph_ne_zero (K : Type*) [Field K] [CharZero K] :
    (∀ b c, (explicitParamsIn K).M₀ b c ≠ 0) ∧ (∀ b c, (explicitParamsIn K).M₁ b c ≠ 0) ∧
      (∀ b c, (explicitParamsIn K).M₂ b c ≠ 0) := by
  obtain ⟨h₀, h₁, h₂⟩ := explicitParamsIn_M K
  refine ⟨fun b c => ?_, fun b c => ?_, fun b c => ?_⟩
  · rw [h₀, Nat.cast_ne_zero]
    exact (graphEntry_pos _ _ _).ne'
  · rw [h₁, Nat.cast_ne_zero]
    exact (graphEntry_pos _ _ _).ne'
  · rw [h₂, Nat.cast_ne_zero]
    exact (graphEntry_pos _ _ _).ne'

/-- Over a field of characteristic zero, the mixed slices of each attachment on each side are
linearly independent. -/
theorem mixed_linearIndependent (K : Type*) [Field K] [CharZero K] (s : Fin 2) :
    LinearIndependent K ((explicitParamsIn K).W₀ s) ∧
      LinearIndependent K ((explicitParamsIn K).W₁ s) ∧
      LinearIndependent K ((explicitParamsIn K).W₂ s) :=
  ⟨linearIndependent_mixedSlice _ _ _ (pure_linearIndependent K s (by decide) (by decide))
      (eq_zero_of_forall_dotProduct K 0 (opp s)),
    linearIndependent_mixedSlice _ _ _ (pure_linearIndependent K s (by decide) (by decide))
      (eq_zero_of_forall_dotProduct K 1 (opp s)),
    linearIndependent_mixedSlice _ _ _ (pure_linearIndependent K s (by decide) (by decide))
      (eq_zero_of_forall_dotProduct K 2 (opp s))⟩

/-- Over a field of characteristic zero, the extra slices of each side of the explicit pair are
linearly independent in each mode. -/
theorem slicesIndependent (K : Type*) [Field K] [CharZero K] (s : Fin 2) :
    (explicitParamsIn K).SlicesIndependent (explicitPlacement K) s := by
  obtain ⟨hΦ₀, hΦ₁, hΦ₂⟩ := explicitShape.adjPlacement_injective (K := K)
  obtain ⟨hM₀, hM₁, hM₂⟩ := graph_ne_zero K
  obtain ⟨hW₀, hW₁, hW₂⟩ := mixed_linearIndependent K s
  have hL := explicitShape.adjPlacement_avoidsLabels K
  exact ⟨(explicitParamsIn K).linearIndependent_attach₀ _ s hL hΦ₀ hM₀ (sig_injective K 0) hW₀
      (localQ_mulVec_injective _ _) (by decide),
    (explicitParamsIn K).linearIndependent_attach₁ _ s hL hΦ₁ hM₁ (sig_injective K 1) hW₁
      (localQ_mulVec_injective _ _) (by decide),
    (explicitParamsIn K).linearIndependent_attach₂ _ s hL hΦ₂ hM₂ (sig_injective K 2) hW₂
      (localQ_mulVec_injective _ _) (by decide)⟩

/-- The superfactorial `∏_{j ≤ n} j!` is positive. -/
theorem superFactorial_pos (n : ℕ) : 0 < Nat.superFactorial n := by
  rw [← Nat.prod_range_succ_factorial]
  exact Finset.prod_pos fun x _ => Nat.factorial_pos x

/-- Over a field of characteristic zero, the scaling `12!² · D_*` of the integer tensors is
nonzero. -/
theorem scaling_ne_zero (K : Type*) [Field K] [CharZero K] :
    ((Nat.factorial 12 ^ 2 * normalizer : ℕ) : K) ≠ 0 := by
  rw [Nat.cast_ne_zero]
  exact (Nat.mul_pos (pow_pos (Nat.factorial_pos 12) 2) (superFactorial_pos 12)).ne'

end Explicit

/-- The reduction for one summand of the explicit pair. Let `K` be a field of characteristic zero
and let `L` be a natural number. Suppose that every residual tensor of side `s`, built over `K`
from the cast parameters, has rank at least `L`. Then the integer tensor `T_s`, viewed over `K`,
has rank at least `2029 + L`. -/
theorem explicitTensor_add_le_tensorRank (K : Type*) [Field K] [CharZero K] (s : Fin 2) {L : ℕ}
    (hres : ∀ z₀ z₁ z₂,
      L ≤ tensorRank ((explicitParamsIn K).residual (explicitPlacement K) s z₀ z₁ z₂)) :
    2029 + L ≤ tensorRank (fun i j o => (explicitTensor s i j o : K)) := by
  rw [explicitTensor_cast]
  have h := (explicitParamsIn K).add_le_tensorRank_tensor _ s
    (explicitShape.adjPlacement_avoidsLabels K) (explicitShape.adjPlacement_scale_ne_zero K)
    (Explicit.slicesIndependent K s) hres
  rw [← tensorRank_smul_eq (Explicit.scaling_ne_zero K)] at h
  exact h

/-- The reduction for the direct sum of the explicit pair. Let `K` be a field of characteristic
zero and let `L` be a natural number. Suppose that every residual tensor of one side `s`, built
over `K` from the cast parameters, has rank at least `L`. Then the direct sum `T₁ ⊕ T₂` of the
integer tensors, viewed over `K`, has rank at least `2 · 2029 + L`. -/
theorem explicitTensor_directSum_add_le_tensorRank (K : Type*) [Field K] [CharZero K] (s : Fin 2)
    {L : ℕ}
    (hres : ∀ z₀ z₁ z₂,
      L ≤ tensorRank ((explicitParamsIn K).residual (explicitPlacement K) s z₀ z₁ z₂)) :
    2 * 2029 + L ≤
      tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : K)) := by
  rw [Tensor.intCast_directSum, explicitTensor_cast, explicitTensor_cast]
  have h := (explicitParamsIn K).add_le_tensorRank_directSum _ s
    (explicitShape.adjPlacement_avoidsLabels K) (explicitShape.adjPlacement_scale_ne_zero K)
    (Explicit.slicesIndependent K) hres
  rw [← tensorRank_smul_eq (Explicit.scaling_ne_zero K), ← directSum_smul] at h
  exact h

/-- The lower bounds `2056` and `4085`. Let `K` be a field of characteristic zero and suppose that
every residual tensor of side `s` over `K` has rank at least `27`. Then `T_s` has rank at least
`2056` over `K`, and the direct sum `T₁ ⊕ T₂` has rank at least `4085` over `K`. -/
theorem explicitTensor_lower_bounds_of_residual (K : Type*) [Field K] [CharZero K] (s : Fin 2)
    (hres : ∀ z₀ z₁ z₂,
      27 ≤ tensorRank ((explicitParamsIn K).residual (explicitPlacement K) s z₀ z₁ z₂)) :
    2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : K)) ∧
      4085 ≤
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : K)) :=
  ⟨explicitTensor_add_le_tensorRank K s hres, explicitTensor_directSum_add_le_tensorRank K s hres⟩

/-- The main theorem, conditional on the bound for the residual tensors over `ℂ`. Suppose that for
both sides `s` every residual tensor over `ℂ` has rank at least `27`. Then over each of `ℚ`, `ℝ`
and `ℂ`, each integer tensor `T_s` has rank in the interval `[2056, 2069]`, their direct sum has
rank in `[4085, 4111]`, and `R(T₁ ⊕ T₂) ≤ 4111 < 4112 ≤ R(T₁) + R(T₂)`. -/
theorem explicitTensor_main_of_residual
    (hres : ∀ s z₀ z₁ z₂,
      27 ≤ tensorRank ((explicitParamsIn ℂ).residual (explicitPlacement ℂ) s z₀ z₁ z₂)) :
    (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℚ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℚ)) ≤ 2069) ∧
      (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℝ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℝ)) ≤ 2069) ∧
      (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℂ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℂ)) ≤ 2069) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) ≤
          4111) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) ≤
          4111) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) ≤
          4111) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℚ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℚ))) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℝ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℝ))) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℂ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℂ))) := by
  have hC : ∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℂ)) := fun s =>
    (explicitTensor_lower_bounds_of_residual ℂ s (hres s)).1
  have hCd : 4085 ≤
      tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) :=
    (explicitTensor_lower_bounds_of_residual ℂ 0 (hres 0)).2
  have hR : ∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℝ)) := fun s =>
    le_tensorRank_intCast_real_of_complex _ (hC s)
  have hQ : ∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℚ)) := fun s =>
    le_tensorRank_intCast_rat_of_complex _ (hC s)
  have hRd := le_tensorRank_intCast_real_of_complex _ hCd
  have hQd := le_tensorRank_intCast_rat_of_complex _ hCd
  obtain ⟨uQ, uQd⟩ := explicitTensor_upper_bounds ℚ
  obtain ⟨uR, uRd⟩ := explicitTensor_upper_bounds ℝ
  obtain ⟨uC, uCd⟩ := explicitTensor_upper_bounds ℂ
  refine ⟨fun s => ⟨hQ s, uQ s⟩, fun s => ⟨hR s, uR s⟩, fun s => ⟨hC s, uC s⟩, ⟨hQd, uQd⟩,
    ⟨hRd, uRd⟩, ⟨hCd, uCd⟩, ?_, ?_, ?_⟩
  · have := hQ 0
    have := hQ 1
    omega
  · have := hR 0
    have := hR 1
    omega
  · have := hC 0
    have := hC 1
    omega

end OpenTanuki.Additivity.ExplicitPair
