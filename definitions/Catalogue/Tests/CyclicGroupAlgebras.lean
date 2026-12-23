import Catalogue.CyclicGroupAlgebras

/-! Checks of the cyclic group algebra definitions against the records O000355, M001250, M001251,
M001253, M001254, and M001273: the products `e_i e_j = e_{(i + j) mod 3}`, a cyclic convolution
`z_k = ∑ i, x_i y_{(k - i) mod 3}` evaluated outside Lean, the formulas of the transforms, the
value of `e^{-2πi/3}`, and the Hartley transforms of lengths 2 and 4. -/

namespace Catalogue.Tests.CyclicGroupAlgebras

open Catalogue OpenTanuki Module

/-! The products `e_i e_j = e_{(i + j) mod 3}` in `R[C_3]`. -/

example (R : Type*) [CommRing R] :
    CyclicGroupAlgebras.basis 3 R 0 * CyclicGroupAlgebras.basis 3 R 0 = CyclicGroupAlgebras.basis 3 R 0 := by
  simp only [CyclicGroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single, one_mul]
  rfl

example (R : Type*) [CommRing R] :
    CyclicGroupAlgebras.basis 3 R 0 * CyclicGroupAlgebras.basis 3 R 1 = CyclicGroupAlgebras.basis 3 R 1 := by
  simp only [CyclicGroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single, one_mul]
  rfl

example (R : Type*) [CommRing R] :
    CyclicGroupAlgebras.basis 3 R 0 * CyclicGroupAlgebras.basis 3 R 2 = CyclicGroupAlgebras.basis 3 R 2 := by
  simp only [CyclicGroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single, one_mul]
  rfl

example (R : Type*) [CommRing R] :
    CyclicGroupAlgebras.basis 3 R 1 * CyclicGroupAlgebras.basis 3 R 0 = CyclicGroupAlgebras.basis 3 R 1 := by
  simp only [CyclicGroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single, one_mul]
  rfl

example (R : Type*) [CommRing R] :
    CyclicGroupAlgebras.basis 3 R 1 * CyclicGroupAlgebras.basis 3 R 1 = CyclicGroupAlgebras.basis 3 R 2 := by
  simp only [CyclicGroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single, one_mul]
  rfl

example (R : Type*) [CommRing R] :
    CyclicGroupAlgebras.basis 3 R 1 * CyclicGroupAlgebras.basis 3 R 2 = CyclicGroupAlgebras.basis 3 R 0 := by
  simp only [CyclicGroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single, one_mul]
  rfl

example (R : Type*) [CommRing R] :
    CyclicGroupAlgebras.basis 3 R 2 * CyclicGroupAlgebras.basis 3 R 0 = CyclicGroupAlgebras.basis 3 R 2 := by
  simp only [CyclicGroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single, one_mul]
  rfl

example (R : Type*) [CommRing R] :
    CyclicGroupAlgebras.basis 3 R 2 * CyclicGroupAlgebras.basis 3 R 1 = CyclicGroupAlgebras.basis 3 R 0 := by
  simp only [CyclicGroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single, one_mul]
  rfl

example (R : Type*) [CommRing R] :
    CyclicGroupAlgebras.basis 3 R 2 * CyclicGroupAlgebras.basis 3 R 2 = CyclicGroupAlgebras.basis 3 R 1 := by
  simp only [CyclicGroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single, one_mul]
  rfl

/-! Cyclic convolution of `(1, 2, 3)` and `(4, 5, 6)` is `(31, 31, 28)`, through the structure
tensor of `R[C_3]`. -/

example : (structureTensor (CyclicGroupAlgebras.basis 3 ℤ)).eval ![1, 2, 3] ![4, 5, 6] =
    ![31, 31, 28] := by
  rw [CyclicGroupAlgebras.structureTensor_basis]
  decide

/-! The discrete Fourier transform is `x̂_k = ∑ j, ω^(jk) x_j`. -/

example (n : ℕ) (R : Type*) [CommRing R] (ω : R) (hω : IsPrincipalRoot ω n)
    (x : CyclicGroupAlgebras n R) (k : Fin n) :
    discreteFourierTransform n R ω hω x k =
      ∑ j : Fin n, ω ^ ((j : ℕ) * k) * (CyclicGroupAlgebras.basis n R).repr x j := by
  simp [discreteFourierTransform, Matrix.mulVec, dotProduct]

/-- The transform of length 2 is `(x_0 + x_1, x_0 - x_1)`. -/
example (x : CyclicGroupAlgebras 2 ℂ) :
    discreteFourierTransformOfLength2 x =
      ![(CyclicGroupAlgebras.basis 2 ℂ).repr x 0 + (CyclicGroupAlgebras.basis 2 ℂ).repr x 1,
        (CyclicGroupAlgebras.basis 2 ℂ).repr x 0 - (CyclicGroupAlgebras.basis 2 ℂ).repr x 1] := by
  funext k
  fin_cases k <;>
    simp [discreteFourierTransformOfLength2, discreteFourierTransform, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, sub_eq_add_neg]

/-- The transform of length 3 sends `e_1` to `(1, ω, ω^2)` with `ω = e^{-2πi/3}`. -/
example : discreteFourierTransformOfLength3 (CyclicGroupAlgebras.basis 3 ℂ 1) =
    ![1, Complex.exp (-2 * Real.pi * Complex.I / 3), Complex.exp (-2 * Real.pi * Complex.I / 3) ^ 2] := by
  funext k
  fin_cases k <;>
    simp [discreteFourierTransformOfLength3, discreteFourierTransform, Matrix.mulVec, dotProduct,
      Finsupp.single_apply]

/-- `e^{-2πi/3} = -1/2 - (√3/2) i`. -/
example : Complex.exp (-2 * Real.pi * Complex.I / 3) = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  have h : -2 * (Real.pi : ℂ) * Complex.I / 3 = ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, hc]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, hs]

/-- The Hartley transform of length 2 is `(x_0 + x_1, x_0 - x_1)`, since `cas 0 = 1` and
`cas π = -1`. -/
example (x : CyclicGroupAlgebras 2 ℝ) :
    discreteHartleyTransform 2 x =
      ![(CyclicGroupAlgebras.basis 2 ℝ).repr x 0 + (CyclicGroupAlgebras.basis 2 ℝ).repr x 1,
        (CyclicGroupAlgebras.basis 2 ℝ).repr x 0 - (CyclicGroupAlgebras.basis 2 ℝ).repr x 1] := by
  funext k
  fin_cases k <;>
    simp [discreteHartleyTransform, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- `cas(2πm/4)` is `1, 1, -1, -1` for `m ≡ 0, 1, 2, 3 (mod 4)`. -/
theorem cas_quarter (m : ℕ) :
    Real.cos (2 * Real.pi * m / 4) + Real.sin (2 * Real.pi * m / 4) =
      if m % 4 = 0 ∨ m % 4 = 1 then 1 else -1 := by
  have hm : (m : ℝ) = ((m % 4 : ℕ) : ℝ) + 4 * ((m / 4 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div m 4).symm
  rw [hm, show 2 * Real.pi * (((m % 4 : ℕ) : ℝ) + 4 * ((m / 4 : ℕ) : ℝ)) / 4 =
      2 * Real.pi * ((m % 4 : ℕ) : ℝ) / 4 + ((m / 4 : ℕ) : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have h4 : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (m % 4)
  · simp
  · rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / 4 = Real.pi / 2 by push_cast; ring]
    simp
  · rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / 4 = Real.pi by push_cast; ring]
    simp
  · rw [show 2 * Real.pi * ((3 : ℕ) : ℝ) / 4 = Real.pi / 2 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.sin_add_pi]
    simp

/-- The Hartley transform of length 4, in which the sine terms do not vanish: its matrix of
values `cas(2πjk/4)`, computed outside Lean, is `((1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1),
(1, -1, -1, 1))`. -/
example (x : CyclicGroupAlgebras 4 ℝ) :
    let r := (CyclicGroupAlgebras.basis 4 ℝ).repr x
    discreteHartleyTransform 4 x =
      ![r 0 + r 1 + r 2 + r 3, r 0 + r 1 - r 2 - r 3, r 0 - r 1 + r 2 - r 3,
        r 0 - r 1 - r 2 + r 3] := by
  intro r
  have hc : ∀ j k : Fin 4, Real.cos (2 * Real.pi * (j : ℕ) * (k : ℕ) / ((4 : ℕ) : ℝ)) +
      Real.sin (2 * Real.pi * (j : ℕ) * (k : ℕ) / ((4 : ℕ) : ℝ)) =
      if (j * k : ℕ) % 4 = 0 ∨ (j * k : ℕ) % 4 = 1 then 1 else -1 := fun j k => by
    rw [← cas_quarter]
    push_cast
    ring_nf
  funext k
  simp only [discreteHartleyTransform, LinearMap.coe_comp, Function.comp_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, hc, Fin.sum_univ_four,
    LinearEquiv.coe_coe, Module.Basis.equivFun_apply]
  fin_cases k <;> simp [r] <;> ring

end Catalogue.Tests.CyclicGroupAlgebras
