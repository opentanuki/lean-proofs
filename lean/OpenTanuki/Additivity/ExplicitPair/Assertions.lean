import OpenTanuki.Additivity.ExplicitPair.RationalForm

/-!
# The explicit pair: modified cores and the two assertions

Fix a side `s` and write `V_i` for the base space of mode `i`, of dimension `n i`. The core of
side `s` is `C^s = ∑ h, x s 0 h ⊗ x s 1 h ⊗ x s 2 h` in `V₀ ⊗ V₁ ⊗ V₂`. For each mode `i`, the
mixed slices `W^s_{ig}`, one for each coordinate `g` of the opposite base, are matrices in the
first and right matrix modes `j i` and `k i`. A modified core of side `s` is a tensor
`C^s + ∑ i, ∑ g, L_i e_g ⊗ᵢ W^s_{ig}`, where each `L_i` is an arbitrary linear map from the
opposite base of mode `i` to the base of mode `i`, and `e_g` is the `g`-th coordinate vector.
Summing over `g` first gives the termwise form
`∑ h, (x₀ ⊗ x₁ ⊗ x₂ + L₀ y₀ ⊗ x₁ ⊗ x₂ + x₀ ⊗ L₁ y₁ ⊗ x₂ + x₀ ⊗ x₁ ⊗ L₂ y₂)`, where `x_i = x s i h`
and `y_i = x (1 - s) i h`.

The lower bound for the explicit pair rests on two assertions about these tensors over `ℂ` at the
integer parameters.

1. Every modified core of either side has rank at least `27`.
2. Every residual tensor of rank at most `26` maps by linear maps on its three modes to a modified
   core of the same side.

Linear maps on the modes do not raise rank. So if a residual tensor had rank at most `26`, the
modified core it maps to would have rank at most `26`, against assertion 1. Hence the two
assertions give the bound `27` for every residual tensor, and with it the main theorem.

Both assertions are stated here as propositions. Assertion 2 is proved in the module
`OpenTanuki.Additivity.ExplicitPair.AgreementSystem` (`Explicit.assertion₂`), and assertion 1
follows from its generic form (`Explicit.assertion₁_of_generic`). The residual tensors in
assertion 2 are those of the rational placement. Write `d₀` and `d₁` for the determinants of the
Vandermonde matrices `Q₀` of the right modes 0 and 1. The integral placement is the rational
placement multiplied by `d₀ d₁`, so the residual tensor of the integral placement with vectors `z`
is the residual tensor of the rational placement with vectors `d₀ d₁ z` (`Params.residual_smul`).
Hence the two placements give the same family of residual tensors, though not the same tensor for
the same vectors. Only the direction from the rational to the integral placement is proved as a
theorem: by `residual_bound_of_rat`, a rank bound for every residual tensor of the rational
placement gives the same bound for every residual tensor of the integral placement.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix

namespace Params

section Ring

variable {S : Shape} {R : Type*} [CommRing R] (P : Params S R)

/-- The core `C^s = ∑ h, x s 0 h ⊗ x s 1 h ⊗ x s 2 h` of side `s`, in the base spaces
`V₀ ⊗ V₁ ⊗ V₂`. -/
def baseSpaceCore (s : Fin 2) : Tensor (S.n 0) (S.n 1) (S.n 2) R :=
  ∑ h, Tensor.pure (P.x s 0 h) (P.x s 1 h) (P.x s 2 h)

/-- The mixed slices `W^s_{0g}` of attachment 0 as the slices of mode 0 of a tensor in
`V₀ ⊗ V₁ ⊗ V₂`. The slice `g` has entry `W^s_{0g} γ β` at `(β, γ)`, since `W^s_{0g}` has rows in
mode 2 and columns in mode 1. -/
def mixedSlices₀ (s : Fin 2) : Tensor (S.n 0) (S.n 1) (S.n 2) R := fun g β γ => P.W₀ s g γ β

/-- The mixed slices `W^s_{1g}` of attachment 1, as matrices with rows in mode 0 and columns in
mode 2. -/
def mixedSlices₁ (s : Fin 2) : Tensor (S.n 1) (S.n 0) (S.n 2) R := fun g α γ => P.W₁ s g γ α

/-- The mixed slices `W^s_{2g}` of attachment 2, as matrices with rows in mode 0 and columns in
mode 1. -/
def mixedSlices₂ (s : Fin 2) : Tensor (S.n 2) (S.n 0) (S.n 1) R := fun g α β => P.W₂ s g α β

/-- The modified core of side `s` with maps `L₀`, `L₁`, `L₂`: the tensor
`C^s + ∑ i, ∑ g, L_i e_g ⊗ᵢ W^s_{ig}` in `V₀ ⊗ V₁ ⊗ V₂`. Each `L_i` is an `n i × n i` matrix, the
map from the opposite base of mode `i` to the base of mode `i`, and `L_i e_g` is its column `g`. -/
def modifiedCore (s : Fin 2) (L₀ : Matrix (Fin (S.n 0)) (Fin (S.n 0)) R)
    (L₁ : Matrix (Fin (S.n 1)) (Fin (S.n 1)) R) (L₂ : Matrix (Fin (S.n 2)) (Fin (S.n 2)) R) :
    Tensor (S.n 0) (S.n 1) (S.n 2) R :=
  (P.baseSpaceCore s).addSliceTerms (P.mixedSlices₀ s) (P.mixedSlices₁ s) (P.mixedSlices₂ s)
    (fun g => L₀ *ᵥ Pi.single g 1) (fun g => L₁ *ᵥ Pi.single g 1) (fun g => L₂ *ᵥ Pi.single g 1)

private theorem sum_mulVec_single_mul {n q : ℕ} (L : Matrix (Fin n) (Fin n) R) (y : Fin q → Vec n R)
    (u : Fin q → R) (α : Fin n) :
    ∑ g, (L *ᵥ Pi.single g 1) α * ∑ h, y h g * u h = ∑ h, (L *ᵥ y h) α * u h := by
  have e : ∀ g, (L *ᵥ Pi.single g 1) α = L α g := fun g => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  calc ∑ g, (L *ᵥ Pi.single g 1) α * ∑ h, y h g * u h
      = ∑ g, L α g * ∑ h, y h g * u h := Finset.sum_congr rfl fun g _ => by rw [e g]
    _ = ∑ h, (L *ᵥ y h) α * u h := by
      simp only [Finset.mul_sum, Matrix.mulVec, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => by ring

/-- The termwise form of a modified core. Write `x_i = x s i h` for the factors of side `s` and
`y_i = x (1 - s) i h` for those of the opposite side. Then the modified core with maps `L_i` is
`∑ h, (x₀ ⊗ x₁ ⊗ x₂ + L₀ y₀ ⊗ x₁ ⊗ x₂ + x₀ ⊗ L₁ y₁ ⊗ x₂ + x₀ ⊗ x₁ ⊗ L₂ y₂)`. -/
theorem modifiedCore_eq_sum (s : Fin 2) (L₀ : Matrix (Fin (S.n 0)) (Fin (S.n 0)) R)
    (L₁ : Matrix (Fin (S.n 1)) (Fin (S.n 1)) R) (L₂ : Matrix (Fin (S.n 2)) (Fin (S.n 2)) R) :
    P.modifiedCore s L₀ L₁ L₂ = ∑ h,
      (Tensor.pure (P.x s 0 h) (P.x s 1 h) (P.x s 2 h) +
        Tensor.pure (L₀ *ᵥ P.x (opp s) 0 h) (P.x s 1 h) (P.x s 2 h) +
        Tensor.pure (P.x s 0 h) (L₁ *ᵥ P.x (opp s) 1 h) (P.x s 2 h) +
        Tensor.pure (P.x s 0 h) (P.x s 1 h) (L₂ *ᵥ P.x (opp s) 2 h)) := by
  funext α β γ
  simp only [modifiedCore, Tensor.addSliceTerms, baseSpaceCore, mixedSlices₀, mixedSlices₁,
    mixedSlices₂, W₀, W₁, W₂, mixedSlice, Matrix.of_apply, Finset.sum_apply, Pi.add_apply,
    Finset.sum_add_distrib, Tensor.pure]
  have h₀ := sum_mulVec_single_mul L₀ (fun h => P.x (opp s) 0 h)
    (fun h => P.x s 2 h γ * P.x s 1 h β) α
  have h₁ := sum_mulVec_single_mul L₁ (fun h => P.x (opp s) 1 h)
    (fun h => P.x s 2 h γ * P.x s 0 h α) β
  have h₂ := sum_mulVec_single_mul L₂ (fun h => P.x (opp s) 2 h)
    (fun h => P.x s 0 h α * P.x s 1 h β) γ
  simp only [← mul_assoc] at h₀ h₁ h₂
  rw [h₀, h₁, h₂]
  congr 1
  · congr 1
    · congr 1
      exact Finset.sum_congr rfl fun h _ => by ring
    · exact Finset.sum_congr rfl fun h _ => by ring
  · exact Finset.sum_congr rfl fun h _ => by ring

/-- With all maps zero, the modified core is the core `C^s`. -/
@[simp] theorem modifiedCore_zero (s : Fin 2) : P.modifiedCore s 0 0 0 = P.baseSpaceCore s := by
  funext α β γ
  simp [modifiedCore, Tensor.addSliceTerms]

/-- Assertion 1 for side `s` with bound `r`: every modified core of side `s` has rank greater than
`r`. -/
def ModifiedCoreBound (s : Fin 2) (r : ℕ) : Prop :=
  ∀ L₀ L₁ L₂, r < tensorRank (P.modifiedCore s L₀ L₁ L₂)

end Ring

section Field

variable {S : Shape} {K : Type*} [Field K] (P : Params S K) (L : Placement S K)

/-- Assertion 2 for side `s` with bound `r`: every residual tensor of side `s` of rank at most `r`
maps to a modified core of side `s` by linear maps on its three modes. -/
def ResidualRecovery (s : Fin 2) (r : ℕ) : Prop :=
  ∀ z₀ z₁ z₂, tensorRank (P.residual L s z₀ z₁ z₂) ≤ r →
    ∃ L₀ L₁ L₂, IsRestriction (P.modifiedCore s L₀ L₁ L₂) (P.residual L s z₀ z₁ z₂)

/-- The two assertions bound the residual tensors. If every modified core of side `s` has rank
greater than `r`, and every residual tensor of side `s` of rank at most `r` maps legwise to a
modified core of side `s`, then every residual tensor of side `s` has rank greater than `r`. -/
theorem lt_tensorRank_residual {s : Fin 2} {r : ℕ} (h₁ : P.ModifiedCoreBound s r)
    (h₂ : P.ResidualRecovery L s r) (z₀ z₁ z₂) : r < tensorRank (P.residual L s z₀ z₁ z₂) := by
  by_contra h
  obtain ⟨L₀, L₁, L₂, hM⟩ := h₂ z₀ z₁ z₂ (not_lt.mp h)
  exact h ((h₁ L₀ L₁ L₂).trans_le hM.tensorRank_le)

end Field

end Params

/-! ## The two assertions at the integer parameters -/

namespace Explicit

/-- The modified core of side `s` of the explicit pair over `ℂ`, with maps `L₀`, `L₁`, `L₂`. -/
noncomputable abbrev modifiedCore (s : Fin 2) (L₀ : Matrix (Fin 12) (Fin 12) ℂ)
    (L₁ : Matrix (Fin 12) (Fin 12) ℂ) (L₂ : Matrix (Fin 13) (Fin 13) ℂ) : Tensor 12 12 13 ℂ :=
  (explicitParamsIn ℂ).modifiedCore s L₀ L₁ L₂

/-- Assertion 1: at the integer parameters, every modified core of either side has complex rank at
least `27`. -/
def Assertion₁ : Prop :=
  ∀ (s : Fin 2) (L₀ : Matrix (Fin 12) (Fin 12) ℂ) (L₁ : Matrix (Fin 12) (Fin 12) ℂ)
    (L₂ : Matrix (Fin 13) (Fin 13) ℂ), 27 ≤ tensorRank (modifiedCore s L₀ L₁ L₂)

/-- Assertion 2: at the integer parameters, a residual tensor of either side with complex rank at
most `26` maps by linear maps on its three modes to a modified core of the same side. The residual
tensors are those of the rational placement. -/
def Assertion₂ : Prop :=
  ∀ (s : Fin 2) z₀ z₁ z₂,
    tensorRank ((explicitParamsIn ℂ).residual (explicitShape.invPlacement ℂ) s z₀ z₁ z₂) ≤ 26 →
      ∃ L₀ L₁ L₂, IsRestriction (modifiedCore s L₀ L₁ L₂)
        ((explicitParamsIn ℂ).residual (explicitShape.invPlacement ℂ) s z₀ z₁ z₂)

/-- Assertions 1 and 2 give the bound for the residual tensors. If both hold, then every residual
tensor of either side of the explicit pair over `ℂ`, built with the integral placement, has rank at
least `27`. This is the hypothesis of `explicitTensor_main_of_residual`. -/
theorem residual_of_assertions (h₁ : Assertion₁) (h₂ : Assertion₂) :
    ∀ s z₀ z₁ z₂,
      27 ≤ tensorRank ((explicitParamsIn ℂ).residual (explicitPlacement ℂ) s z₀ z₁ z₂) := fun s =>
  residual_bound_of_rat ℂ s fun z₀ z₁ z₂ =>
    (explicitParamsIn ℂ).lt_tensorRank_residual (explicitShape.invPlacement ℂ) (r := 26) (h₁ s)
      (h₂ s) z₀ z₁ z₂

end Explicit

/-- The main theorem, conditional on assertions 1 and 2. Suppose that every modified core of
either side has complex rank at least `27`, and that every residual tensor of either side with
complex rank at most `26` maps legwise to a modified core. Then over each of `ℚ`, `ℝ` and `ℂ`,
each integer tensor `T_s` has rank in the interval `[2056, 2069]`, their direct sum has rank in
`[4085, 4111]`, and `R(T₁ ⊕ T₂) ≤ 4111 < 4112 ≤ R(T₁) + R(T₂)`. -/
theorem explicitTensor_main_of_assertions (h₁ : Explicit.Assertion₁) (h₂ : Explicit.Assertion₂) :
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
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℂ))) :=
  explicitTensor_main_of_residual (Explicit.residual_of_assertions h₁ h₂)

end OpenTanuki.Additivity.ExplicitPair
