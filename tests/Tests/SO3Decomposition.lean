import OpenTanuki.RepresentationTheory.SO3Decomposition

/-! Checks of the Clebsch–Gordan decompositions. The transvectant values are those computed from
the recursive definition with sympy, and the invertibility of the stacked matrices of the
transvectants (degrees at most six) and of the rational Clebsch–Gordan tensors (degrees at most
three) is checked in `check_decomposition.py` in the agent's scratch directory. -/

namespace OpenTanuki.Tests.SO3Decomposition

open OpenTanuki OpenTanuki.RepresentationTheory MvPolynomial
open scoped TensorProduct DirectSum

/-- The form `x` as a binary form of degree one. -/
noncomputable def formX : SU2Rep ℚ 1 := SU2Rep.monomialBasis ℚ 1 1

/-- The form `y` as a binary form of degree one. -/
noncomputable def formY : SU2Rep ℚ 1 := SU2Rep.monomialBasis ℚ 1 0

theorem coe_formX : (formX : MvPolynomial (Fin 2) ℚ) = X 0 := by
  simp [formX, SU2Rep.monomialBasis_apply, SU2Rep.monomialForm_eq]

theorem coe_formY : (formY : MvPolynomial (Fin 2) ℚ) = X 1 := by
  simp [formY, SU2Rep.monomialBasis_apply, SU2Rep.monomialForm_eq]

/-- The component of `x ⊗ y` of degree two is `xy`. -/
example : (SU2Rep.transvectantSum ℚ 1 1 (formX ⊗ₜ formY) 0 : MvPolynomial (Fin 2) ℚ) =
    X 0 * X 1 := by
  rw [SU2Rep.transvectantSum_tmul, SU2Rep.transvectantBilin_apply_coe, coe_formX, coe_formY]
  simp

/-- The component of `x ⊗ y` of degree zero is the first transvectant `(x, y)₁ = 1`. -/
example : (SU2Rep.transvectantSum ℚ 1 1 (formX ⊗ₜ formY) 1 : MvPolynomial (Fin 2) ℚ) = 1 := by
  rw [SU2Rep.transvectantSum_tmul, SU2Rep.transvectantBilin_apply_coe, coe_formX, coe_formY]
  simp [transvectant_succ, pderiv_X]

/-- The component of `y ⊗ x` of degree zero is `(y, x)₁ = -1`. -/
example : (SU2Rep.transvectantSum ℚ 1 1 (formY ⊗ₜ formX) 1 : MvPolynomial (Fin 2) ℚ) = -1 := by
  rw [SU2Rep.transvectantSum_tmul, SU2Rep.transvectantBilin_apply_coe, coe_formX, coe_formY]
  simp [transvectant_succ, pderiv_X]

/-- The second transvectant of `x²` and `y²` is `4`, through the closed form for `x^m` and
`y^n`. -/
example : transvectant 2 (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) (X 1 ^ 2) = 4 := by
  rw [transvectant_X_pow, smul_eq_C_mul]
  simp only [Nat.descFactorial_self, Nat.factorial_two, Nat.reduceMul, Nat.cast_ofNat, Nat.sub_self,
    pow_zero, mul_one, map_ofNat]

/-- Spin one half times spin one half is spin one plus spin zero, as sl₂ modules and as
representations of `SL₂(ℚ)`. -/
noncomputable example : SU2Rep ℚ 1 ⊗[ℚ] SU2Rep ℚ 1 ≃ₗ⁅ℚ, LieAlgebra.SpecialLinear.sl (Fin 2) ℚ⁆
    ⨁ r : Fin (min 1 1 + 1), SU2Rep ℚ (1 + 1 - 2 * r) :=
  SU2Rep.tensorEquiv ℚ 1 1

noncomputable example : ((SU2Rep.slRepresentation ℚ 2).tprod (SU2Rep.slRepresentation ℚ 3)).Equiv
    (Representation.directSum fun r : Fin (min 2 3 + 1) =>
      SU2Rep.slRepresentation ℚ (2 + 3 - 2 * r)) :=
  SU2Rep.tensorEquivSL ℚ 2 3

/-- The dimensions match: `2 · 2 = 3 + 1`. -/
example : Module.finrank ℚ (⨁ r : Fin (min 1 1 + 1), SU2Rep ℚ (1 + 1 - 2 * r)) = 4 := by
  rw [Module.finrank_directSum]
  simp only [SU2Rep.finrank_eq]
  decide

/-- Over the rationals, `V₁ ⊗ V₁ ≅ V₂ ⊕ V₁ ⊕ V₀` as so(3) modules, by the Clebsch–Gordan
tensors. -/
noncomputable example : SO3Rep ℚ 1 ⊗[ℚ] SO3Rep ℚ 1 ≃ₗ⁅ℚ, LieAlgebra.Orthogonal.so (Fin 3) ℚ⁆
    ⨁ r : Fin (2 * min 1 1 + 1), SO3Rep ℚ (1 + 1 - r) :=
  SO3Rep.tensorEquiv 1 1

/-- The dimensions match: `5 · 3 = 7 + 5 + 3`. -/
example : Module.finrank ℚ (⨁ r : Fin (2 * min 2 1 + 1), SO3Rep ℚ (2 + 1 - r)) = 15 := by
  rw [Module.finrank_directSum]
  simp only [SO3Rep.finrank_eq]
  decide

/-- The decomposition over a field containing a square root of minus one. -/
noncomputable example : SO3Rep ℂ 2 ⊗[ℂ] SO3Rep ℂ 2 ≃ₗ⁅ℂ, LieAlgebra.Orthogonal.so (Fin 3) ℂ⁆
    ⨁ r : Fin (2 * min 2 2 + 1), SO3Rep ℂ (2 + 2 - r) :=
  SO3Rep.tensorEquivOfMulSelf ℂ Complex.I Complex.I_mul_I 2 2

end OpenTanuki.Tests.SO3Decomposition
