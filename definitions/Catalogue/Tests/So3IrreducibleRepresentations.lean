import Catalogue.So3IrreducibleRepresentations

/-! Checks of the definitions of the records O001050, M003400, M003401, M003402, M003405, M003407,
and M003410 against values computed independently in Python with sympy: the solid harmonics from
the derivatives of Legendre polynomials, the Clebsch-Gordan tensors by solving the equivariance
equations of the vector fields of rotations, the Condon-Shortley coefficients from sympy's tables,
and the Gaunt coefficients from exact monomial integrals over the sphere (`compute_reps.py` in the
scratch directory of the representations share). -/

namespace Catalogue.Tests.So3IrreducibleRepresentations

open Catalogue OpenTanuki OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.SO3Rep
open MvPolynomial
open OpenTanuki.FieldTheory OpenTanuki.FieldTheory.MultiQuadFast

/-- A tensor from its entries in the lexicographic order of `(i, j, o)`. -/
def tensorOfList (m n k : ℕ) (L : List ℚ) : Tensor m n k ℚ :=
  fun i j o => L.getD ((i.val * n + j.val) * k + o.val) 0

/-- The Clebsch-Gordan tensor `V₁ × V₁ → V₁`, computed from the equivariance equations: the
cross product in the basis `y, z, x`. -/
theorem clebschGordan_1_1_1 : clebschGordan 1 1 1 =
    tensorOfList 3 3 3 [0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0,
      0, 0, 0] :=
  (eq_clebschGordan ((isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

/-- The Clebsch-Gordan tensor `V₁ × V₁ → V₂`, computed from the equivariance equations. -/
theorem clebschGordan_1_1_2 : clebschGordan 1 1 2 =
    tensorOfList 3 3 5 [0, 0, 2, 0, 3, 0, -6, 0, 0, 0, -3, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, -4, 0,
      0, 0, 0, 0, -6, 0, -3, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 2, 0, -3] :=
  (eq_clebschGordan ((isEquivariantTensor_rat_iff _).mpr
    ⟨by decide +kernel, by decide +kernel⟩) (by decide +kernel)).symm

/-! The object O001050: the basis of real solid harmonics. -/

/-- The basis of `V₁` is `y, z, x`: its first vector is `y`. -/
example : (So3IrreducibleRepresentations.basis ℚ 1 0 : MvPolynomial (Fin 3) ℚ) = X 1 := by
  simp [So3IrreducibleRepresentations.basis, solidHarmonic, sinHarmonic, sinPoly_succ, cosPoly_zero,
    sinPoly_zero, zonalPoly_zero]

/-- The middle basis vector of `V₂` is `z² - (x² + y²)/2`. -/
example : (So3IrreducibleRepresentations.basis ℚ 2 2 : MvPolynomial (Fin 3) ℚ) =
    X 2 ^ 2 - C (1 / 2) * (X 0 ^ 2 + X 1 ^ 2) := by
  simp only [So3IrreducibleRepresentations.basis, basis_apply, solidHarmonic, cosHarmonic,
    zonalPoly, Finset.sum_range_succ, map_add]
  norm_num [zonalCoeff, zsSubst_monomial]
  ring

/-- The first basis vector of `V₂` is `2xy`. -/
example : (So3IrreducibleRepresentations.basis ℚ 2 0 : MvPolynomial (Fin 3) ℚ) =
    2 * X 0 * X 1 := by
  simp only [So3IrreducibleRepresentations.basis, basis_apply, solidHarmonic, sinHarmonic]
  norm_num [zonalPoly_zero, sinPoly_succ, cosPoly_succ, sinPoly_zero, cosPoly_zero]
  ring

/-- The space `V₃` has dimension seven. -/
example : Module.finrank ℚ (So3IrreducibleRepresentations ℚ 3) = 7 := finrank_eq ℚ 3

/-! The map M003400: the Clebsch-Gordan tensor of SO(3). -/

/-- In `V₁` with the basis `y, z, x`, the Clebsch-Gordan tensor `V₁ × V₁ → V₁` sends `(y, z)` to
`x`, as the cross product does. -/
example : so3ClebschGordanTensor ℚ 1 1 1 (So3IrreducibleRepresentations.basis ℚ 1 0)
    (So3IrreducibleRepresentations.basis ℚ 1 1) = So3IrreducibleRepresentations.basis ℚ 1 2 := by
  simp only [so3ClebschGordanTensor, cgBilin, So3IrreducibleRepresentations.basis,
    tensorBilin_basis, clebschGordan_1_1_1]
  simp [Fin.sum_univ_three, castTensor, tensorOfList]

/-- The Clebsch-Gordan tensor `V₁ × V₁ → V₂` sends `(y, y)` to `2 Y_{2,0} + 3 Y_{2,2}`, which is
`-6` times the projection of `y²` onto the harmonic quadratics. -/
example : so3ClebschGordanTensor ℚ 1 1 2 (So3IrreducibleRepresentations.basis ℚ 1 0)
    (So3IrreducibleRepresentations.basis ℚ 1 0) =
      (2 : ℚ) • So3IrreducibleRepresentations.basis ℚ 2 2 +
        (3 : ℚ) • So3IrreducibleRepresentations.basis ℚ 2 4 := by
  simp only [so3ClebschGordanTensor, cgBilin, So3IrreducibleRepresentations.basis,
    tensorBilin_basis, clebschGordan_1_1_2]
  simp [Fin.sum_univ_five, castTensor, tensorOfList]

/-! The map M003401: the Condon-Shortley Clebsch-Gordan tensor of SO(3). -/

/-- The radicands `2, 3, 5` of the multiquadratic field of the coefficients checked below. -/
def primes : Fin 3 → ℚ := ![2, 3, 5]

theorem primes_nonneg : ∀ t, 0 ≤ primes t := by decide

/-- The coupling of two vectors to a scalar has `⟨1 -1; 1 1 | 0 0⟩ = 1/√3`, the value of sympy's
table of Clebsch-Gordan coefficients. -/
example : so3CondonShortleyClebschGordanTensor 1 1 0 (Pi.single 0 1) (Pi.single 2 1) 0 =
    ((1 / 3 * Real.sqrt 3 : ℝ) : ℂ) := by
  have h : CondonShortley.coeff 2 2 0 0 2 0 = 1 / 3 * Real.sqrt 3 := by
    rw [← CondonShortley.realEmbedding_coeffTerms primes primes_nonneg (by decide +kernel),
      show CondonShortley.coeffTerms primes 2 2 0 0 2 0 = [(2, 1/3)] by decide +kernel,
      CondonShortley.realEmbedding_ofTerms_single primes primes_nonneg (by norm_num)]
    simp [Fin.prod_univ_succ, primes, Nat.testBit]
  simp [so3CondonShortleyClebschGordanTensor, Catalogue.tensorBilin_apply, Tensor.eval,
    Pi.single_apply, CondonShortley.condonShortleySO3, condonShortley]
  rw [h]
  push_cast
  ring

/-- The coupling of two vectors to a scalar vanishes when the magnetic numbers do not add up:
`⟨1 -1; 1 0 | 0 0⟩ = 0`. -/
example : so3CondonShortleyClebschGordanTensor 1 1 0 (Pi.single 0 1) (Pi.single 1 1) 0 = 0 := by
  simp [so3CondonShortleyClebschGordanTensor, Catalogue.tensorBilin_apply, Tensor.eval,
    Pi.single_apply, CondonShortley.condonShortleySO3, condonShortley, CondonShortley.coeff]

/-! The map M003402: the real orthonormal Clebsch-Gordan tensor of SO(3). -/

/-- The real orthonormal Clebsch-Gordan tensor of three vectors has unit Frobenius norm, like the
Levi-Civita symbol divided by `√6`. -/
example : ∑ i, ∑ j, ∑ o, ((so3RealClebschGordanTensor 1 1 1 (Pi.single i 1) (Pi.single j 1)) o) ^ 2
    = 1 := by
  refine Eq.trans ?_ (sum_sq_realClebschGordan (l := 1) (m := 1) (k := 1) (by decide))
  simp [so3RealClebschGordanTensor, Catalogue.tensorBilin_apply, Tensor.eval, Pi.single_apply]

/-- The real orthonormal Clebsch-Gordan tensor of three vectors sends the first two basis vectors to
`1/√6` times the third, the value of the Levi-Civita symbol divided by `√6`. -/
example : so3RealClebschGordanTensor 1 1 1 (Pi.single 0 1) (Pi.single 1 1) 2 =
    1 / Real.sqrt 6 := by
  have hs : ∀ i : Fin (2 * 1 + 1), realScale 1 i = Real.sqrt (1 / 3) := by
    intro i
    have hw : weight 1 i = 1 / 3 := by fin_cases i <;> decide +kernel
    rw [realScale, hw]
    push_cast
    rfl
  have h3 : Real.sqrt (1 / 3) ≠ 0 := by positivity
  have ho : ∀ i j o, orthoTensor 1 1 1 i j o = Real.sqrt 3 * (clebschGordan 1 1 1 i j o : ℝ) := by
    intro i j o
    rw [orthoTensor, hs, hs, hs, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_one]
    have : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
  have hsum : ∑ i, ∑ j, ∑ o, orthoTensor 1 1 1 i j o ^ 2 = 18 := by
    simp only [ho, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), clebschGordan_1_1_1]
    simp [Fin.sum_univ_three, tensorOfList]
    norm_num
  simp only [so3RealClebschGordanTensor, Catalogue.tensorBilin_apply, Tensor.eval, Pi.single_apply,
    realClebschGordan, hsum]
  simp [ho, clebschGordan_1_1_1, tensorOfList]
  rw [show (18 : ℝ) = 3 * 6 by norm_num, Real.sqrt_mul (by norm_num)]
  have h6 : Real.sqrt 6 ≠ 0 := by positivity
  have h3' : Real.sqrt 3 ≠ 0 := by positivity
  field_simp

/-! The map M003405: the Clebsch-Gordan decomposition. -/

/-- The component in `V₁` of the decomposition of `V₁ ⊗ V₁` sends `(y, z)` to `x`. -/
example : so3TensorProductDecomposition ℚ 1 1 (So3IrreducibleRepresentations.basis ℚ 1 0)
    (So3IrreducibleRepresentations.basis ℚ 1 1) ⟨1, by decide⟩ =
      So3IrreducibleRepresentations.basis ℚ 1 2 := by
  simp only [so3TensorProductDecomposition, TensorProduct.curry_apply, LieModuleHom.coe_toLinearMap,
    cgSum_tmul]
  simp only [cgBilin, So3IrreducibleRepresentations.basis]
  erw [tensorBilin_basis]
  simp [Fin.sum_univ_three, castTensor, tensorOfList, clebschGordan_1_1_1]

/-! The map M003407: the Gaunt product. -/

/-- The Gaunt product `V₁ × V₁ → V₂` of `z` with itself has the coordinate `2/3` at
`Y_{2,0} = z² - (x² + y²)/2`, since `z² = (2/3) Y_{2,0} + 1/3` on the unit sphere. -/
example : (So3IrreducibleRepresentations.basis ℚ 2).repr
    (gauntProduct ℚ 1 1 2 (So3IrreducibleRepresentations.basis ℚ 1 1)
      (So3IrreducibleRepresentations.basis ℚ 1 1)) 2 = 2 / 3 := by
  have h1 : solidHarmonic (K := ℚ) 1 1 = X 2 := by
    simp [solidHarmonic, cosHarmonic, zonalPoly_one]
  have h2 : solidHarmonic (K := ℚ) 2 ⟨2, by decide⟩ =
      X 2 ^ 2 - C (1 / 2) * (X 0 ^ 2 + X 1 ^ 2) := by
    simp only [solidHarmonic, cosHarmonic, zonalPoly, Finset.sum_range_succ, map_add]
    norm_num [zonalCoeff, zsSubst_monomial]
    ring
  have hw : weight 2 ⟨2, by decide⟩ = 1 / 5 := by decide +kernel
  have hg : gaunt 1 1 2 1 1 ⟨2, by decide⟩ = 2 / 15 := by
    rw [gaunt, h1, h2, sphereMean_apply, show (1 + 1 + 2) / 2 = 2 from rfl, pow_two,
      Module.End.mul_apply]
    simp [laplacian_apply, Fin.sum_univ_three, pderiv_X, Nat.factorial, Pi.single_apply,
      ← constantCoeff_eq, map_ofNat]
    norm_num
  simp only [gauntProduct, So3IrreducibleRepresentations.basis, tensorBilin_basis, map_sum,
    map_smul, Module.Basis.repr_self]
  simp [Fin.sum_univ_five, castTensor]
  rw [show (2 : Fin (2 * 2 + 1)) = ⟨2, by decide⟩ from rfl, hg, hw]
  norm_num

/-! The map M003410: the real spherical harmonics. -/

/-- At the point `(1, 2, 3)`, the zonal harmonic `z² - (x² + y²)/2` of degree two is `13/2`. -/
example : eval ![1, 2, 3] (realSphericalHarmonics ℚ 2 2) = 13 / 2 := by
  simp only [realSphericalHarmonics, solidHarmonic, cosHarmonic, zonalPoly, Finset.sum_range_succ,
    map_add]
  norm_num [zonalCoeff, zsSubst_monomial]

/-- At the point `(1, 2, 3)`, the harmonic `2xy` of degree two is `4`. -/
example : eval ![1, 2, 3] (realSphericalHarmonics ℚ 2 0) = 4 := by
  simp only [realSphericalHarmonics, solidHarmonic, sinHarmonic]
  norm_num [zonalPoly_zero, sinPoly_succ, cosPoly_succ, sinPoly_zero, cosPoly_zero]

end Catalogue.Tests.So3IrreducibleRepresentations
