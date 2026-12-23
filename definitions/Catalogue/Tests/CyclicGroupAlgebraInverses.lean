import Catalogue.Maps.CyclicConvolutionInverse
import Catalogue.Maps.InverseDiscreteFourierTransform

/-! Checks of the definitions of M001622 and M001252 against the records. The inverse
`C_x⁻¹ u` agrees for every `n` with the coordinates of the inverse of the generic element of
`F[C_n]`, and for `n = 2` it is `(x_0, -x_1)/(x_0^2 - x_1^2)`. The inverse discrete Fourier
transform of length `4` over `ZMod 5` with `ω = 2`, computed outside Lean, sends `e_1` to
`(4, 2, 1, 3)` and the transform `(0, 4, 3, 2)` of `(1, 2, 3, 4)` back to `(1, 2, 3, 4)`. -/

namespace Catalogue.Tests.CyclicGroupAlgebraInverses

open Catalogue OpenTanuki Module MvPolynomial

/-- The inverse `C_x⁻¹ u` is the inverse of the generic element of `F[C_n]`: the circulant matrix
`C_x` is the matrix of multiplication by `x`, and `u` holds the coordinates of `1 = e_0`. -/
example (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    cyclicConvolutionInverse n F = inverseRational (CyclicGroupAlgebras.basis n F) := by
  have h1 : (1 : CyclicGroupAlgebras n F) = CyclicGroupAlgebras.basis n F 0 := by
    rw [CyclicGroupAlgebras.basis_apply, ofAdd_zero, MonoidAlgebra.one_def]
  simp only [cyclicConvolutionInverse, inverseRational, CyclicGroupAlgebras.structureTensor_basis,
    h1, Basis.repr_self]
  congr 2
  · ext k j
    simp only [Matrix.of_apply, Tensor.cyclicConvolution]
    have hc : ∀ i : Fin n, ((i : ℕ) + j) % n = k ↔ i = k - j := fun i => by
      rw [eq_sub_iff_add_eq, Fin.ext_iff, Fin.val_add]
    simp only [hc, apply_ite (algebraMap F _), map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · funext o
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- For `n = 2`, `x⁻¹ = (x_0 e_0 - x_1 e_1)/(x_0^2 - x_1^2)`. -/
example (F : Type*) [Field F] :
    let x := StraightLine.Division.vars 2 F
    cyclicConvolutionInverse 2 F = ![x 0 / (x 0 * x 0 - x 1 * x 1), -x 1 / (x 0 * x 0 - x 1 * x 1)] := by
  intro x
  have hC : (Matrix.of fun k j : Fin 2 => x (k - j)) = !![x 0, x 1; x 1, x 0] := by
    ext k j
    fin_cases k <;> fin_cases j <;> rfl
  funext k
  simp only [cyclicConvolutionInverse]
  rw [hC]
  simp only [Matrix.inv_def, Matrix.adjugate_fin_two_of, Matrix.det_fin_two_of]
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply,
    Ring.inverse_eq_inv', div_eq_inv_mul]

/-! The inverse discrete Fourier transform of length 4 over `ZMod 5` with `ω = 2`. -/

/-- `4` is its own inverse in `ZMod 5`. -/
instance : Invertible ((4 : ℕ) : ZMod 5) := ⟨4, by decide, by decide⟩

/-- `2` is a principal fourth root of unity in `ZMod 5`. -/
theorem principal2 : IsPrincipalRoot (2 : ZMod 5) 4 :=
  ⟨by decide, fun l h1 h2 => by interval_cases l <;> decide⟩

/-- `2⁻¹ = 3` in `ZMod 5`. -/
theorem inverse_two : Ring.inverse (2 : ZMod 5) = 3 := by
  have : (2 : ZMod 5) = ((⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ) : ZMod 5) := rfl
  rw [this, Ring.inverse_unit]
  rfl

/-- The coordinates of the inverse transform of length 4 over `ZMod 5` with `ω = 2`. -/
theorem idft_coords (X : Fin 4 → ZMod 5) :
    (CyclicGroupAlgebras.basis 4 (ZMod 5)).equivFun (inverseDiscreteFourierTransform 4 (ZMod 5) 2 principal2 X) =
      (Matrix.of fun j k : Fin 4 => (4 : ZMod 5) * 3 ^ ((j : ℕ) * k)).mulVec X := by
  simp only [inverseDiscreteFourierTransform, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply, inverse_two]
  rfl

example : (CyclicGroupAlgebras.basis 4 (ZMod 5)).equivFun
    (inverseDiscreteFourierTransform 4 (ZMod 5) 2 principal2 ![0, 1, 0, 0]) = ![4, 2, 1, 3] := by
  rw [idft_coords]
  decide

example : (CyclicGroupAlgebras.basis 4 (ZMod 5)).equivFun
    (inverseDiscreteFourierTransform 4 (ZMod 5) 2 principal2 ![0, 4, 3, 2]) = ![1, 2, 3, 4] := by
  rw [idft_coords]
  decide

/-- The inverse transform inverts the discrete Fourier transform of length 4 over `ZMod 5`. -/
example (x : CyclicGroupAlgebras 4 (ZMod 5)) :
    inverseDiscreteFourierTransform 4 (ZMod 5) 2 principal2
      (discreteFourierTransform 4 (ZMod 5) 2 principal2 x) = x := by
  apply (CyclicGroupAlgebras.basis 4 (ZMod 5)).equivFun.injective
  rw [idft_coords]
  simp only [discreteFourierTransform, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  have h : (Matrix.of fun j k : Fin 4 => (4 : ZMod 5) * 3 ^ ((j : ℕ) * k)) *
      Matrix.of (fun k j : Fin 4 => (2 : ZMod 5) ^ ((j : ℕ) * k)) = 1 := by
    decide
  rw [h, Matrix.one_mulVec]

end Catalogue.Tests.CyclicGroupAlgebraInverses
