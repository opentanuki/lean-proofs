import Catalogue.Su2IrreducibleRepresentations

/-! Checks of the definitions of the records O001051, M003403, M003404, and M003406 against values
computed independently in Python with sympy: the Clebsch-Gordan tensors of SU(2) from the closed
formula of the transvectants, normalized, the Condon-Shortley coefficients from sympy's tables, and
the transvectants of monomials (`compute_reps.py` in the scratch directory of the representations
share). -/

namespace Catalogue.Tests.Su2IrreducibleRepresentations

open Catalogue OpenTanuki OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.SU2Rep
open MvPolynomial
open OpenTanuki.FieldTheory OpenTanuki.FieldTheory.MultiQuadFast

/-- A tensor from its entries in the lexicographic order of `(i, j, o)`. -/
def tensorOfList (m n k : ℕ) (L : List ℚ) : Tensor m n k ℚ :=
  fun i j o => L.getD ((i.val * n + j.val) * k + o.val) 0

/-- The Clebsch-Gordan tensor of two spins one half to spin zero, the determinant `f₀ g₁ - f₁ g₀`
of the linear forms `f₀ y + f₁ x` and `g₀ y + g₁ x`. -/
theorem clebschGordanSU2_1_1_0 : clebschGordanSU2 1 1 0 = tensorOfList 2 2 1 [0, 1, -1, 0] :=
  (eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

/-- The Clebsch-Gordan tensor of two spins one half to spin one, the product of linear forms. -/
theorem clebschGordanSU2_1_1_2 : clebschGordanSU2 1 1 2 =
    tensorOfList 2 2 3 [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1] :=
  (eq_clebschGordanSU2 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)).symm

/-! The object O001051: the monomial basis. -/

/-- The basis vector of index one of the binary cubics is `x y²`. -/
example : (Su2IrreducibleRepresentations.basis ℚ 3 1 : MvPolynomial (Fin 2) ℚ) = X 0 * X 1 ^ 2 := by
  simp [Su2IrreducibleRepresentations.basis, monomialForm_eq]

/-- The binary forms of degree four have dimension five. -/
example : Module.finrank ℚ (Su2IrreducibleRepresentations ℚ 4) = 5 := finrank_eq ℚ 4

/-! The map M003403: the Clebsch-Gordan tensor of SU(2). -/

/-- The Clebsch-Gordan tensor of two spins one half to spin zero sends `(y, x)` to `1`. -/
example : su2ClebschGordanTensor ℚ 1 1 0 (Su2IrreducibleRepresentations.basis ℚ 1 0)
    (Su2IrreducibleRepresentations.basis ℚ 1 1) = Su2IrreducibleRepresentations.basis ℚ 0 0 := by
  simp only [su2ClebschGordanTensor, Su2IrreducibleRepresentations.basis, tensorBilin_basis,
    clebschGordanSU2_1_1_0]
  simp [SO3Rep.castTensor, tensorOfList]

/-- The Clebsch-Gordan tensor of two spins one half to spin zero sends `(x, y)` to `-1`. -/
example : su2ClebschGordanTensor ℚ 1 1 0 (Su2IrreducibleRepresentations.basis ℚ 1 1)
    (Su2IrreducibleRepresentations.basis ℚ 1 0) = -Su2IrreducibleRepresentations.basis ℚ 0 0 := by
  simp only [su2ClebschGordanTensor, Su2IrreducibleRepresentations.basis, tensorBilin_basis,
    clebschGordanSU2_1_1_0]
  simp [SO3Rep.castTensor, tensorOfList]

/-- The Clebsch-Gordan tensor of two spins one half to spin one sends `(y, x)` to `x y`. -/
example : su2ClebschGordanTensor ℚ 1 1 2 (Su2IrreducibleRepresentations.basis ℚ 1 0)
    (Su2IrreducibleRepresentations.basis ℚ 1 1) = Su2IrreducibleRepresentations.basis ℚ 2 1 := by
  simp only [su2ClebschGordanTensor, Su2IrreducibleRepresentations.basis, tensorBilin_basis,
    clebschGordanSU2_1_1_2]
  simp [Fin.sum_univ_three, SO3Rep.castTensor, tensorOfList]

/-! The map M003404: the Condon-Shortley Clebsch-Gordan tensor of SU(2). -/

/-- The radicands `2, 3` of the multiquadratic field of the coefficients checked below. -/
def primes : Fin 2 → ℚ := ![2, 3]

theorem primes_nonneg : ∀ t, 0 ≤ primes t := by decide

/-- The singlet of two spins one half has `⟨1/2 -1/2; 1/2 1/2 | 0 0⟩ = -1/√2`, the value of sympy's
table of Clebsch-Gordan coefficients. -/
example : su2CondonShortleyClebschGordanTensor 1 1 0 (Pi.single 0 1) (Pi.single 1 1) 0 =
    -(1 / 2 * Real.sqrt 2) := by
  have h : CondonShortley.coeff 1 1 0 0 1 0 = -(1 / 2) * Real.sqrt 2 := by
    rw [← CondonShortley.realEmbedding_coeffTerms primes primes_nonneg (by decide +kernel),
      show CondonShortley.coeffTerms primes 1 1 0 0 1 0 = [(1, -1/2)] by decide +kernel,
      CondonShortley.realEmbedding_ofTerms_single primes primes_nonneg (by norm_num)]
    simp [Fin.prod_univ_succ, primes, Nat.testBit]
    ring
  simp [su2CondonShortleyClebschGordanTensor, Catalogue.tensorBilin_apply, Tensor.eval,
    Pi.single_apply, condonShortley]
  rw [h]
  ring

/-! The map M003406: the decomposition by transvectants. -/

/-- The first transvectant of `x` and `y` is their Jacobian determinant, the constant `1`. -/
example : (monomialBasis ℚ 0).repr (su2TensorProductDecomposition ℚ 1 1
    (Su2IrreducibleRepresentations.basis ℚ 1 1) (Su2IrreducibleRepresentations.basis ℚ 1 0)
      ⟨1, by decide⟩) 0 = 1 := by
  simp only [su2TensorProductDecomposition, TensorProduct.curry_apply,
    LieModuleHom.coe_toLinearMap, transvectantSum_tmul, Su2IrreducibleRepresentations.basis]
  erw [monomialBasis_repr_transvectant]
  decide +kernel

end Catalogue.Tests.Su2IrreducibleRepresentations
