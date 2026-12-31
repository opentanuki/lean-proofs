import Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Algebra.Structure
import Mathlib.Analysis.Complex.Basic

/-! Over the complex numbers, multiplication of `2 × 2` matrices over `ℂ[t]/(t²)` has tensor rank at most `21`.
The algebra is `M_2(ℂ) ⊗ ℂ[t]/(t²)`, and the structure tensor in the basis `t^k E_ij` is the Kronecker product of the
tensor of `2 × 2` matrix multiplication with that of `ℂ[t]/(t²)`. Strassen's seven products and the three products
`x_0 y_0`, `(x_0 + x_1)(y_0 + y_1)`, `x_1 y_1` for `ℂ[t]/(t²)` give a Kronecker product decomposition with `21`
terms. -/

namespace MatrixAlgebrasOverTruncatedPolynomialRings.R003461
open OpenTanuki Catalogue Polynomial

/-- The exponent `k` and the position `(i, j)` of the basis element `t^k E_ij` with a given index. -/
def dec (I : Fin (2 * (2 * 2))) : Fin 2 × Fin 2 × Fin 2 :=
  ((finProdFinEquiv.symm I).1, finProdFinEquiv.symm (finProdFinEquiv.symm I).2)

/-- The structure constants `(t^k E_ij)(t^l E_rs) = δ_jr t^(k+l) E_is`, with `t² = 0`, over the integers. -/
def tableZ : Tensor (2 * (2 * 2)) (2 * (2 * 2)) (2 * (2 * 2)) ℤ := fun I J O =>
  if (dec I).2.2 = (dec J).2.1 ∧ (dec O).2.1 = (dec I).2.1 ∧ (dec O).2.2 = (dec J).2.2 ∧
      ((dec I).1 : ℕ) + (dec J).1 = (dec O).1 then 1 else 0

theorem mod_coeff (R : Type) [Field R] (k l m : Fin 2) :
    ((X ^ (k : ℕ) * X ^ (l : ℕ) : R[X]) %ₘ X ^ 2).coeff m = if (k : ℕ) + l = m then 1 else 0 := by
  have h0 : (1 : R[X]) %ₘ X ^ 2 = 1 :=
    (modByMonic_eq_self_iff (monic_X_pow 2)).mpr (by rw [degree_one, degree_X_pow]; norm_num)
  have h1 : (X : R[X]) %ₘ X ^ 2 = X :=
    (modByMonic_eq_self_iff (monic_X_pow 2)).mpr (by rw [degree_X, degree_X_pow]; norm_num)
  fin_cases k <;> fin_cases l <;> fin_cases m <;>
    simp [h0, h1, ← pow_two, coeff_one, coeff_X]

theorem structure_eq (R : Type) [Field R] (I J O : Fin (2 * (2 * 2))) :
    structureTensor (MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 R) I J O = (tableZ I J O : R) := by
  obtain ⟨⟨k, ij⟩, rfl⟩ := finProdFinEquiv.surjective I
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective ij
  obtain ⟨⟨l, ij'⟩, rfl⟩ := finProdFinEquiv.surjective J
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective ij'
  obtain ⟨⟨m, pq⟩, rfl⟩ := finProdFinEquiv.surjective O
  obtain ⟨⟨p, q⟩, rfl⟩ := finProdFinEquiv.surjective pq
  rw [structureTensor_apply, MatrixAlgebrasOverTruncatedPolynomialRings.basis, matrixBasisOver_apply,
    matrixBasisOver_apply, matrixBasisOver_repr]
  simp only [tableZ, dec, Equiv.symm_apply_apply]
  by_cases hj : j = i'
  · subst hj
    rw [Matrix.single_mul_single_same, Matrix.single_apply]
    by_cases hpq : i = p ∧ j' = q
    · obtain ⟨rfl, rfl⟩ := hpq
      simp only [and_self, ite_true, true_and]
      rw [TruncatedCoefficients.basis, monicQuotientBasis_apply, monicQuotientBasis_apply,
        ← AdjoinRoot.mk_X, ← map_pow, ← map_pow, ← map_mul, monicQuotientBasis_repr_mk, mod_coeff]
      split_ifs <;> simp
    · rw [ite_eq_right (fun h => hpq ⟨h.1, h.2⟩), ite_eq_right (fun h => hpq ⟨h.2.1.symm, h.2.2.1.symm⟩)]
      simp
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ hj, ite_eq_right (fun h => hj h.1)]
    simp

/-- The left factors of the decomposition. -/
def leftZ : Fin 21 → Fin (2 * (2 * 2)) → ℤ :=
  ![![1, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 0, -1, 0, 0, 0, 0],
    ![1, 0, 0, 1, 1, 0, 0, 1],
    ![0, 0, 1, 1, 0, 0, 1, 1],
    ![1, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1],
    ![1, 1, 0, 0, 1, 1, 0, 0],
    ![-1, 0, 1, 0, -1, 0, 1, 0],
    ![0, 1, 0, -1, 0, 1, 0, -1],
    ![0, 0, 0, 0, 1, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, -1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1, 0, -1]]

/-- The right factors of the decomposition. -/
def rightZ : Fin 21 → Fin (2 * (2 * 2)) → ℤ :=
  ![![1, 0, 0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, -1, 0, 0, 0, 0],
    ![-1, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0],
    ![1, 0, 0, 1, 1, 0, 0, 1],
    ![1, 0, 0, 0, 1, 0, 0, 0],
    ![0, 1, 0, -1, 0, 1, 0, -1],
    ![-1, 0, 1, 0, -1, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1],
    ![1, 1, 0, 0, 1, 1, 0, 0],
    ![0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 0, 0, 1, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, -1],
    ![0, 0, 0, 0, -1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1]]

/-- The output factors of the decomposition. -/
def outZ : Fin 21 → Fin (2 * (2 * 2)) → ℤ :=
  ![![1, 0, 0, 1, -1, 0, 0, -1],
    ![0, 0, 1, -1, 0, 0, -1, 1],
    ![0, 1, 0, 1, 0, -1, 0, -1],
    ![1, 0, 1, 0, -1, 0, -1, 0],
    ![-1, 1, 0, 0, 1, -1, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, -1],
    ![1, 0, 0, 0, -1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1, -1],
    ![0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, -1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, -1, 1],
    ![0, 0, 0, 0, 0, -1, 0, -1],
    ![0, 0, 0, 0, -1, 0, -1, 0],
    ![0, 0, 0, 0, 1, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, -1, 0, 0, 0]]

set_option maxHeartbeats 4000000 in
theorem decomp : ∀ I J O, tableZ I J O = ∑ t, leftZ t I * rightZ t J * outZ t O := by
  decide +kernel

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplicationOverTruncatedPolynomials 2 2 ℂ) ≤ 21 := by
  have e : OpenTanuki.bilinearRank (Catalogue.matrixMultiplicationOverTruncatedPolynomials 2 2 ℂ) =
      tensorRank (structureTensor (MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 ℂ)) :=
    algebraRank_eq _
  have hT : structureTensor (MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 ℂ) =
      fun I J O => (tableZ I J O : ℂ) := by
    funext I J O
    exact structure_eq ℂ I J O
  rw [e, hT]
  exact tensorRank_le_of_int ℂ tableZ leftZ rightZ outZ decomp

end MatrixAlgebrasOverTruncatedPolynomialRings.R003461