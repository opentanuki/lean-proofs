import OpenTanuki.Additivity.ExplicitPair.Reduction

/-!
# The explicit pair: the rational construction

Over a field in which the Vandermonde determinants are nonzero, the coordinate change of a local
right space can use the inverse of `Q₀` instead of its adjugate:
`y ↦ (Q₀⁻¹ y_head, y_tail - Q_tail Q₀⁻¹ y_head)`. These coordinate changes with scale `1` form the
rational placement, and the construction with this placement is the rational construction. The
integral placement is the rational placement multiplied by `d₀ d₁`, and the tensor is linear in
the placement. Hence the integer tensors `T₁` and `T₂` of the explicit pair, viewed over `ℚ`, are
`D_*³` times the rational tensors, where `D_* = ∏_{j ≤ 12} j!`. In other words, they are the
rational construction with every factor of every term multiplied by `D_*`.

Multiplying the placement by a scalar `c` multiplies every attachment matrix by `c`, which the
arbitrary vectors of a residual tensor absorb: the residual tensor of the scaled placement with
vectors `z` is the residual tensor of the original placement with vectors `c z`. Since the integral
placement is the rational placement multiplied by the nonzero scalar `d₀ d₁`, the two placements
give the same family of residual tensors, though not the same tensor for the same vectors. Only
the direction needed for the lower bound is proved as a theorem: a rank bound for every residual
tensor of the rational placement gives the same bound for every residual tensor of the integral
placement.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix

/-! ## Scaling a placement -/

section Scaling

variable {R : Type*} [CommRing R]

/-- A placement multiplied by a scalar `c`: the scale and the three coordinate changes are all
multiplied by `c`. -/
def Placement.smul {S : Shape} (c : R) (L : Placement S R) : Placement S R where
  scale := c * L.scale
  Φ₀ := c • L.Φ₀
  Φ₁ := c • L.Φ₁
  Φ₂ := c • L.Φ₂

private theorem localTerms_smul_right {t p u dI dJ dK : ℕ} (c : R) (labB : Fin t → Vec dI R)
    (labD : Fin p → Fin u → Vec dI R) (lB : Fin t → Vec dJ R) (lD : Fin p → Fin u → Vec dJ R)
    (rB : Fin t → Vec dK R) (rD : Fin u → Vec dK R) :
    localTerms labB labD lB lD (fun b => c • rB b) (fun c' => c • rD c') =
      c • localTerms labB labD lB lD rB rD := by
  simp only [localTerms, pure_smul_right, smul_add, Finset.smul_sum]

namespace Params

variable {S : Shape} (P : Params S R) (L : Placement S R)

/-- The tensor is linear in the placement: multiplying the placement by `c` multiplies the tensor
of each side by `c`. -/
theorem tensor_smul_placement (c : R) (s : Fin 2) : P.tensor (L.smul c) s = c • P.tensor L s := by
  simp only [tensor, slices₀, slices₁, slices₂, Placement.smul, Matrix.smul_mulVec,
    localTerms_smul_right, swap_smul, cycle_smul, mul_smul, smul_add]

end Params

end Scaling

/-! ## The rational placement -/

section Rational

variable {K : Type*} [Field K]

/-- The coordinate change of a local right space of dimension `n + r` with the inverse of `Q₀`:
`y ↦ base (Q₀⁻¹ y_head) + slot (y_tail - Q_tail Q₀⁻¹ y_head)`. -/
noncomputable def invChange {n r e : ℕ} (base : Vec n K →ₗ[K] Vec e K)
    (slot : Vec r K →ₗ[K] Vec e K) : Vec (n + r) K →ₗ[K] Vec e K :=
  base ∘ₗ (headQ n : Matrix (Fin n) (Fin n) K)⁻¹.mulVecLin ∘ₗ
      LinearMap.funLeft K K (Fin.castAdd r) +
    slot ∘ₗ (LinearMap.funLeft K K (Fin.natAdd n) -
      (tailQ n r : Matrix (Fin r) (Fin n) K).mulVecLin ∘ₗ
        (headQ n : Matrix (Fin n) (Fin n) K)⁻¹.mulVecLin ∘ₗ LinearMap.funLeft K K (Fin.castAdd r))

/-- When `det Q₀ ≠ 0`, the integral coordinate change is `det Q₀` times the rational one. -/
theorem det_smul_invChange {n r e : ℕ} (hd : (headQ n : Matrix (Fin n) (Fin n) K).det ≠ 0)
    (base : Vec n K →ₗ[K] Vec e K) (slot : Vec r K →ₗ[K] Vec e K) :
    (headQ n : Matrix (Fin n) (Fin n) K).det • invChange base slot = adjChange base slot := by
  have hadj : (headQ n : Matrix (Fin n) (Fin n) K).det • (headQ n : Matrix (Fin n) (Fin n) K)⁻¹ =
      (headQ n).adjugate := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.mpr hd), one_smul]
  refine LinearMap.ext fun v => ?_
  simp only [invChange, adjChange, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, Matrix.mulVecLin_apply, smul_add, ← map_smul,
    smul_sub, ← Matrix.smul_mulVec, hadj]
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← Matrix.smul_mulVec, hadj]

/-- The rational placement of a shape: scale `1` and the coordinate changes with the inverses of
the Vandermonde matrices `Q₀`. -/
noncomputable def Shape.invPlacement (S : Shape) (K : Type*) [Field K] : Placement S K where
  scale := 1
  Φ₀ := LinearMap.toMatrix' (invChange (n := S.n 1) (r := S.r 0)
    (appendLeft.comp (appendLeft.comp appendLeft)) (appendRight.comp appendLeft))
  Φ₁ := LinearMap.toMatrix' (invChange (n := S.n 0) (r := S.r 1)
    (appendLeft.comp (appendLeft.comp appendLeft)) appendRight)
  Φ₂ := LinearMap.toMatrix' (invChange (n := S.n 1) (r := S.r 2)
    (appendLeft.comp (appendLeft.comp appendLeft)) (appendRight.comp appendRight))

/-- When the two Vandermonde determinants `d₀` and `d₁` are nonzero, the integral placement is the
rational placement multiplied by its scale `d₀ d₁`. -/
theorem Shape.adjPlacement_eq_smul (S : Shape)
    (h₀ : (headQ (S.n 0) : Matrix (Fin (S.n 0)) (Fin (S.n 0)) K).det ≠ 0)
    (h₁ : (headQ (S.n 1) : Matrix (Fin (S.n 1)) (Fin (S.n 1)) K).det ≠ 0) :
    S.adjPlacement K = (S.invPlacement K).smul (S.adjPlacement K).scale := by
  simp only [Shape.adjPlacement, Shape.invPlacement, Placement.smul, mul_one]
  congr 1
  · rw [← det_smul_invChange h₁, smul_smul, map_smul]
  · rw [← det_smul_invChange h₀, smul_smul, map_smul, mul_comm]
  · rw [← det_smul_invChange h₁, smul_smul, map_smul]

end Rational

/-- The integer tensors over `ℚ` are `D_*³` times the rational tensors. Let `T_s^ℚ` be the tensor
of side `s` built over `ℚ` from the parameters of the explicit pair with the rational placement.
Then the integer tensor `T_s`, viewed over `ℚ`, equals `D_*³ T_s^ℚ`, where
`D_* = ∏_{j ≤ 12} j!`. -/
theorem explicitTensor_cast_rat (s : Fin 2) :
    (fun i j o => ((explicitTensor s i j o : ℤ) : ℚ)) =
      ((Explicit.normalizer : ℚ) ^ 3) •
        (explicitParamsIn ℚ).tensor (explicitShape.invPlacement ℚ) s := by
  have hd : ∀ n : ℕ, (headQ n : Matrix (Fin n) (Fin n) ℚ).det ≠ 0 := by
    intro n
    rw [headQ, Matrix.det_vandermonde_ne_zero_iff]
    intro d d' h
    have : ((d : ℕ) : ℚ) = ((d' : ℕ) : ℚ) := by simpa using h
    exact Fin.ext (Nat.cast_injective this)
  rw [explicitTensor_cast, explicitPlacement, Shape.adjPlacement_eq_smul _ (hd _) (hd _),
    Params.tensor_smul_placement, smul_smul]
  congr 1
  have hs := explicitPlacement_scale ℚ
  simp only [explicitPlacement] at hs
  rw [hs, show Explicit.normalizer = Nat.factorial 12 * Nat.superFactorial 11 from
    Nat.superFactorial_succ 11]
  push_cast
  ring

/-! ## Residual tensors under scaling of the placement -/

section Residual

variable {K : Type*} [Field K] {S : Shape} (P : Params S K) (L : Placement S K)

/-- Multiplying the placement by `c` multiplies the attachment matrices of attachment 0 by `c`. -/
theorem Params.attach₀_smul (c : K) (s : Fin 2) : P.attach₀ (L.smul c) s = c • P.attach₀ L s := by
  simp only [Params.attach₀, Placement.smul, Matrix.smul_mulVec, map_smul, localTerms_smul_right,
    swap_smul, cycle_smul]

/-- Multiplying the placement by `c` multiplies the attachment matrices of attachment 1 by `c`. -/
theorem Params.attach₁_smul (c : K) (s : Fin 2) : P.attach₁ (L.smul c) s = c • P.attach₁ L s := by
  simp only [Params.attach₁, Placement.smul, Matrix.smul_mulVec, map_smul, localTerms_smul_right,
    swap_smul, cycle_smul]

/-- Multiplying the placement by `c` multiplies the attachment matrices of attachment 2 by `c`. -/
theorem Params.attach₂_smul (c : K) (s : Fin 2) : P.attach₂ (L.smul c) s = c • P.attach₂ L s := by
  simp only [Params.attach₂, Placement.smul, Matrix.smul_mulVec, map_smul, localTerms_smul_right]

/-- Modifying a base tensor by extra slices multiplied by `c` is the same as modifying it by the
original extra slices with the vectors multiplied by `c`. -/
theorem addSliceTerms_smul_slices {a₀ a₁ a₂ s₀ s₁ s₂ : ℕ} (c : K) (T : Tensor a₀ a₁ a₂ K)
    (M₀ : Tensor s₀ a₁ a₂ K) (M₁ : Tensor s₁ a₀ a₂ K) (M₂ : Tensor s₂ a₀ a₁ K)
    (z₀ : Fin s₀ → Vec a₀ K) (z₁ : Fin s₁ → Vec a₁ K) (z₂ : Fin s₂ → Vec a₂ K) :
    T.addSliceTerms (c • M₀) (c • M₁) (c • M₂) z₀ z₁ z₂ =
      T.addSliceTerms M₀ M₁ M₂ (fun b => c • z₀ b) (fun b => c • z₁ b) (fun b => c • z₂ b) := by
  funext i j o
  simp only [Tensor.addSliceTerms, Pi.smul_apply, smul_eq_mul]
  congr 1
  · congr 1
    · congr 1
      exact Finset.sum_congr rfl fun b _ => by ring
    · exact Finset.sum_congr rfl fun b _ => by ring
  · exact Finset.sum_congr rfl fun b _ => by ring

/-- The residual tensors of a scaled placement. The residual tensor of side `s` for the placement
multiplied by `c`, with vectors `z`, is the residual tensor for the original placement with the
vectors `c z`. -/
theorem Params.residual_smul (c : K) (s : Fin 2) (z₀ : Fin S.labels₀ → Vec S.a₀ K)
    (z₁ : Fin S.labels₁ → Vec S.a₁ K) (z₂ : Fin S.labels₂ → Vec S.a₂ K) :
    P.residual (L.smul c) s z₀ z₁ z₂ =
      P.residual L s (fun b => c • z₀ b) (fun b => c • z₁ b) (fun b => c • z₂ b) := by
  rw [Params.residual, P.attach₀_smul, P.attach₁_smul, P.attach₂_smul, addSliceTerms_smul_slices]
  rfl

end Residual

/-- A rank bound for the residual tensors transfers from the rational placement to the integral
placement. Let `K` be a field of characteristic zero and `L` a natural number. Suppose that every
residual tensor of side `s` over `K` built with the rational placement has rank at least `L`. Then
so does every residual tensor of side `s` built with the integral placement, which is the
hypothesis of `explicitTensor_add_le_tensorRank` and `explicitTensor_main_of_residual`. -/
theorem residual_bound_of_rat (K : Type*) [Field K] [CharZero K] (s : Fin 2) {L : ℕ}
    (hres : ∀ z₀ z₁ z₂,
      L ≤ tensorRank ((explicitParamsIn K).residual (explicitShape.invPlacement K) s z₀ z₁ z₂)) :
    ∀ z₀ z₁ z₂,
      L ≤ tensorRank ((explicitParamsIn K).residual (explicitPlacement K) s z₀ z₁ z₂) := by
  intro z₀ z₁ z₂
  rw [explicitPlacement, Shape.adjPlacement_eq_smul _ (headQ_det_ne_zero _) (headQ_det_ne_zero _),
    Params.residual_smul]
  exact hres _ _ _

end OpenTanuki.Additivity.ExplicitPair
