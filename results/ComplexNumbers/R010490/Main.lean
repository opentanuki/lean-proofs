import Catalogue.ComplexNumbers
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.SelectionFlattening
import OpenTanuki.Border.BaseChange
import OpenTanuki.Border.Transform
import Mathlib.Analysis.Complex.Basic

/-! Over the real numbers, multiplication of complex numbers `(a + bi)(c + di)` has border rank `2`.
The algebra is unital of dimension `2`, so the unit gives an identity slice and the border rank is at
least `2`. Border rank does not change under the extension from `ℝ` to `ℂ`, and over `ℂ` the two
products `(x_0 + i x_1)(y_0 + i y_1)` and `(x_0 - i x_1)(y_0 - i y_1)` give the real part as half
their sum and the imaginary part as `-i/2` times their difference. -/

namespace ComplexNumbers.R010490
open OpenTanuki Catalogue Module

/-- A unital algebra of dimension `d` has border rank at least `d`: multiplying by the unit gives an
identity slice of the structure tensor. -/
theorem le_bilinearBorderRank_of_unit {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]
    [Module.Finite F A] {d : ℕ} (b : Basis (Fin d) F A) :
    d ≤ OpenTanuki.bilinearBorderRank (LinearMap.mul F A) := by
  rw [OpenTanuki.bilinearBorderRank_mul_eq b]
  let c : Matrix (Fin 1) (Fin d) F := fun _ j => b.repr 1 j
  have hT : ∀ i o, Tensor.mapSecond c (structureTensor b) i 0 o = if i = o then 1 else 0 := by
    intro i o
    simp only [Tensor.mapSecond, c, structureTensor_apply]
    have h1 : b i * 1 = ∑ j, b.repr 1 j • (b i * b j) := by
      conv_lhs => rw [← b.sum_repr 1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm]
    have h2 := congrArg (fun x => b.repr x o) h1
    simp only [mul_one, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply] at h2
    rw [← h2]
  have hsel := le_borderRank_of_selection_first (Tensor.mapSecond c (structureTensor b))
    (fun i => (0, i)) (fun i i' => by rw [hT])
  exact hsel.trans (borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapSecond _))

/-- The integer structure constants of the complex numbers in the basis `1, i`. -/
def cplx : Tensor 2 2 2 ℤ := fun a b c =>
  if a = 0 ∧ b = 0 ∧ c = 0 then 1 else if a = 1 ∧ b = 1 ∧ c = 0 then -1
  else if ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ c = 1 then 1 else 0

theorem structureTensor_complex :
    structureTensor (ComplexNumbers.basis ℝ) = fun a b c => ((cplx a b c : ℤ) : ℝ) := by
  have h0 : ComplexNumbers.basis ℝ 0 = 1 := by
    rw [ComplexNumbers.basis, monicQuotientBasis_apply]
    simp
  have h1 : ComplexNumbers.basis ℝ 1 = AdjoinRoot.root _ := by
    rw [ComplexNumbers.basis, monicQuotientBasis_apply]
    simp
  have hsq : AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ℝ) *
      AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ℝ) = -1 := by
    have := AdjoinRoot.mk_self (f := (Polynomial.X ^ 2 + 1 : Polynomial ℝ))
    rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at this
    linear_combination this
  funext a b c
  simp only [structureTensor, bilinearTensor, LinearMap.mul_apply']
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, h0, one_mul]
    rw [← h0, Module.Basis.repr_self]
    fin_cases c <;> simp [cplx]
  · simp only [Fin.zero_eta, Fin.mk_one, h0, one_mul]
    rw [Module.Basis.repr_self]
    fin_cases c <;> simp [cplx]
  · simp only [Fin.zero_eta, Fin.mk_one, h0, mul_one]
    rw [Module.Basis.repr_self]
    fin_cases c <;> simp [cplx]
  · simp only [Fin.mk_one, h1, hsq]
    rw [← h0, map_neg, Module.Basis.repr_self]
    fin_cases c <;> simp [cplx]

/-- Over `ℂ`, the tensor of complex multiplication has rank at most `2`. -/
theorem cplx_upper : borderRank (fun a b c => ((cplx a b c : ℤ) : ℝ)) ≤ 2 := by
  rw [← borderRank_map (L := ℂ)]
  refine borderRank_le_of_decomposition
    { a := ![![1, Complex.I], ![1, -Complex.I]]
      b := ![![1, Complex.I], ![1, -Complex.I]]
      c := ![![1 / 2, -Complex.I / 2], ![1 / 2, Complex.I / 2]]
      coefficients := fun a b c => ?_ }
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [cplx, Fin.sum_univ_two, Complex.ext_iff]

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.complexMultiplication ℝ) = 2 := by
  apply le_antisymm
  · rw [Catalogue.complexMultiplication, bilinearBorderRank_mul_eq (ComplexNumbers.basis ℝ),
      structureTensor_complex]
    exact cplx_upper
  · exact le_bilinearBorderRank_of_unit (ComplexNumbers.basis ℝ)

end ComplexNumbers.R010490