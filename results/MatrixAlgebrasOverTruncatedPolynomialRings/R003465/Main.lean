import Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import OpenTanuki.Catalogue.IntegerCertificate

namespace MatrixAlgebrasOverTruncatedPolynomialRings.R003465
open OpenTanuki Catalogue

/-- The integer structure constants of `M_2(R[t]/(t^2))` in the basis `t^k E_ij`:
`t^k E_ij · t^l E_jm = t^(k+l) E_im`. -/
def m2t : Tensor (2 * (2 * 2)) (2 * (2 * 2)) (2 * (2 * 2)) ℤ := fun a b c =>
  if ((finProdFinEquiv.symm (finProdFinEquiv.symm a).2).2 =
        (finProdFinEquiv.symm (finProdFinEquiv.symm b).2).1 ∧
      (finProdFinEquiv.symm (finProdFinEquiv.symm c).2).1 =
        (finProdFinEquiv.symm (finProdFinEquiv.symm a).2).1 ∧
      (finProdFinEquiv.symm (finProdFinEquiv.symm c).2).2 =
        (finProdFinEquiv.symm (finProdFinEquiv.symm b).2).2 ∧
      ((finProdFinEquiv.symm a).1 : ℕ) + (finProdFinEquiv.symm b).1 = (finProdFinEquiv.symm c).1)
  then 1 else 0

theorem tb_repr (k l m : Fin 2) :
    (TruncatedCoefficients.basis 2 ℂ).repr (TruncatedCoefficients.basis 2 ℂ k *
      TruncatedCoefficients.basis 2 ℂ l) m = if (k : ℕ) + l = m then 1 else 0 := by
  have h0 : TruncatedCoefficients.basis 2 ℂ 0 = 1 := by
    rw [TruncatedCoefficients.basis, monicQuotientBasis_apply]
    simp
  have h1 : TruncatedCoefficients.basis 2 ℂ 1 = AdjoinRoot.root _ := by
    rw [TruncatedCoefficients.basis, monicQuotientBasis_apply]
    simp
  have hsq : AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial ℂ) *
      AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial ℂ) = 0 := by
    have := AdjoinRoot.mk_self (f := (Polynomial.X ^ 2 : Polynomial ℂ))
    rw [map_pow, AdjoinRoot.mk_X] at this
    rw [← sq]
    exact this
  fin_cases k <;> fin_cases l
  · simp only [Fin.zero_eta, h0, one_mul]
    rw [← h0, Module.Basis.repr_self]
    fin_cases m <;> simp
  · simp only [Fin.zero_eta, Fin.mk_one, h0, one_mul]
    rw [Module.Basis.repr_self]
    fin_cases m <;> simp
  · simp only [Fin.zero_eta, Fin.mk_one, h0, mul_one]
    rw [Module.Basis.repr_self]
    fin_cases m <;> simp
  · simp only [Fin.mk_one, h1, hsq, map_zero]
    fin_cases m <;> simp

theorem structureTensor_m2t :
    structureTensor (MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 ℂ) =
      fun a b c => ((m2t a b c : ℤ) : ℂ) := by
  funext a b c
  obtain ⟨⟨k, ij⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective ij
  obtain ⟨⟨k', ij'⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective ij'
  obtain ⟨⟨k'', pq⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨⟨p, q⟩, rfl⟩ := finProdFinEquiv.surjective pq
  simp only [structureTensor, bilinearTensor, LinearMap.mul_apply',
    MatrixAlgebrasOverTruncatedPolynomialRings.basis, matrixBasisOver_apply, matrixBasisOver_repr,
    m2t, Equiv.symm_apply_apply]
  simp only [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> fin_cases p <;> fin_cases q <;>
    simp [tb_repr]

/-- First factors of a decomposition with `21` terms: Strassen's seven products of `2 × 2`
matrices, each computed over `R[t]/(t^2)` with the three products `u_0 v_0`,
`(u_0 + u_1)(v_0 + v_1)`, `u_1 v_1`. -/
def facA : Fin 21 → Fin (2 * (2 * 2)) → ℤ := ![![1, 0, 0, 1, 0, 0, 0, 0],
      ![1, 0, 0, 1, 1, 0, 0, 1],
      ![0, 0, 0, 0, 1, 0, 0, 1],
      ![0, 0, 1, 1, 0, 0, 0, 0],
      ![0, 0, 1, 1, 0, 0, 1, 1],
      ![0, 0, 0, 0, 0, 0, 1, 1],
      ![1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 1],
      ![1, 1, 0, 0, 0, 0, 0, 0],
      ![1, 1, 0, 0, 1, 1, 0, 0],
      ![0, 0, 0, 0, 1, 1, 0, 0],
      ![-1, 0, 1, 0, 0, 0, 0, 0],
      ![-1, 0, 1, 0, -1, 0, 1, 0],
      ![0, 0, 0, 0, -1, 0, 1, 0],
      ![0, 1, 0, -1, 0, 0, 0, 0],
      ![0, 1, 0, -1, 0, 1, 0, -1],
      ![0, 0, 0, 0, 0, 1, 0, -1]]

/-- Second factors. -/
def facB : Fin 21 → Fin (2 * (2 * 2)) → ℤ := ![![1, 0, 0, 1, 0, 0, 0, 0],
      ![1, 0, 0, 1, 1, 0, 0, 1],
      ![0, 0, 0, 0, 1, 0, 0, 1],
      ![1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 1, 0, -1, 0, 0, 0, 0],
      ![0, 1, 0, -1, 0, 1, 0, -1],
      ![0, 0, 0, 0, 0, 1, 0, -1],
      ![-1, 0, 1, 0, 0, 0, 0, 0],
      ![-1, 0, 1, 0, -1, 0, 1, 0],
      ![0, 0, 0, 0, -1, 0, 1, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 1],
      ![1, 1, 0, 0, 0, 0, 0, 0],
      ![1, 1, 0, 0, 1, 1, 0, 0],
      ![0, 0, 0, 0, 1, 1, 0, 0],
      ![0, 0, 1, 1, 0, 0, 0, 0],
      ![0, 0, 1, 1, 0, 0, 1, 1],
      ![0, 0, 0, 0, 0, 0, 1, 1]]

/-- Output coefficients. -/
def facC : Fin 21 → Fin (2 * (2 * 2)) → ℤ := ![![1, 0, 0, 1, -1, 0, 0, -1],
      ![0, 0, 0, 0, 1, 0, 0, 1],
      ![0, 0, 0, 0, -1, 0, 0, -1],
      ![0, 0, 1, -1, 0, 0, -1, 1],
      ![0, 0, 0, 0, 0, 0, 1, -1],
      ![0, 0, 0, 0, 0, 0, -1, 1],
      ![0, 1, 0, 1, 0, -1, 0, -1],
      ![0, 0, 0, 0, 0, 1, 0, 1],
      ![0, 0, 0, 0, 0, -1, 0, -1],
      ![1, 0, 1, 0, -1, 0, -1, 0],
      ![0, 0, 0, 0, 1, 0, 1, 0],
      ![0, 0, 0, 0, -1, 0, -1, 0],
      ![-1, 1, 0, 0, 1, -1, 0, 0],
      ![0, 0, 0, 0, -1, 1, 0, 0],
      ![0, 0, 0, 0, 1, -1, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, -1],
      ![0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, -1],
      ![1, 0, 0, 0, -1, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, -1, 0, 0, 0]]


theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplicationOverTruncatedPolynomials 2 2 ℂ)) ≤ 21 := by
  have hb := quadraticComplexity_bilinearPolynomials_mul
    (MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 ℂ)
  rw [structureTensor_m2t] at hb
  change StraightLine.quadraticComplexity
    (bilinearPolynomials (LinearMap.mul ℂ (MatrixAlgebrasOverTruncatedPolynomialRings 2 2 ℂ))) ≤ 21
  rw [hb]
  exact (Tensor.quadraticComplexity_le_tensorRank _).trans
    (tensorRank_le_of_int ℂ m2t facA facB facC (by decide +kernel))

end MatrixAlgebrasOverTruncatedPolynomialRings.R003465