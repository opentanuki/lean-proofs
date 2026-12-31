import Mathlib.Basic.Complex.Basic
import Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.Schoolbook

namespace MatrixAlgebrasOverTruncatedPolynomialRings.R003467
open OpenTanuki Catalogue

theorem root_pow_eq (d : ℕ) (e : ℕ) (he : e < d) :
    AdjoinRoot.root (Polynomial.X ^ d : Polynomial ℂ) ^ e = TruncatedCoefficients.basis d ℂ ⟨e, he⟩ := by
  rw [TruncatedCoefficients.basis, monicQuotientBasis_apply]

theorem root_pow_zero (d : ℕ) (e : ℕ) (he : d ≤ e) :
    AdjoinRoot.root (Polynomial.X ^ d : Polynomial ℂ) ^ e = 0 := by
  rw [show e = d + (e - d) by omega, pow_add]
  have : AdjoinRoot.root (Polynomial.X ^ d : Polynomial ℂ) ^ d = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  rw [this, zero_mul]

/-- The structure constants of `M_n(ℂ[t]/(t^d))` in the basis `t^k E_ij`. -/
theorem mt_entry (n d : ℕ) (k k' k'' : Fin d) (i j i' j' i'' j'' : Fin n) :
    structureTensor (MatrixAlgebrasOverTruncatedPolynomialRings.basis n d ℂ)
      (finProdFinEquiv (k, finProdFinEquiv (i, j))) (finProdFinEquiv (k', finProdFinEquiv (i', j')))
      (finProdFinEquiv (k'', finProdFinEquiv (i'', j''))) =
      if j = i' ∧ i'' = i ∧ j'' = j' ∧ (k'' : ℕ) = k + k' then 1 else 0 := by
  classical
  rw [structureTensor_apply, MatrixAlgebrasOverTruncatedPolynomialRings.basis, matrixBasisOver_apply,
    matrixBasisOver_apply, matrixBasisOver_repr]
  by_cases hji : j = i'
  · subst hji
    rw [Matrix.single_mul_single_same, Matrix.single_apply]
    by_cases hij : i = i'' ∧ j' = j''
    · obtain ⟨rfl, rfl⟩ := hij
      simp only [and_self, ite_true, true_and]
      have hb : ∀ e : Fin d, TruncatedCoefficients.basis d ℂ e =
          AdjoinRoot.root (Polynomial.X ^ d : Polynomial ℂ) ^ (e : ℕ) := fun e => by
        rw [TruncatedCoefficients.basis, monicQuotientBasis_apply]
      rw [hb, hb, ← pow_add]
      by_cases hlt : (k : ℕ) + k' < d
      · rw [root_pow_eq d _ hlt, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hk : (k'' : ℕ) = k + k'
        · rw [ite_eq_left (Fin.ext hk.symm), ite_eq_left hk]
        · rw [ite_eq_right (fun h => hk (by rw [← h])), ite_eq_right hk]
      · rw [root_pow_zero d _ (by omega), map_zero, Finsupp.coe_zero, Pi.zero_apply, ite_eq_right]
        have := k''.isLt
        omega
    · have h2 : ¬ (j = j ∧ i'' = i ∧ j'' = j' ∧ (k'' : ℕ) = k + k') := by
        rintro ⟨-, h3, h4, -⟩
        exact hij ⟨h3.symm, h4.symm⟩
      rw [ite_eq_right hij, ite_eq_right h2, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  · have h0 : (Matrix.single i j (TruncatedCoefficients.basis d ℂ k) *
        Matrix.single i' j' (TruncatedCoefficients.basis d ℂ k')) i'' j'' = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : j = x
      · subst hx
        simp [Matrix.single_apply, Ne.symm hji]
      · simp [Matrix.single_apply, hx]
    rw [h0, map_zero, Finsupp.coe_zero, Pi.zero_apply, ite_eq_right (fun h => hji h.1)]

/-- The power of `t` of a basis index. -/
def mtK (a : Fin (2 * (2 * 2))) : Fin 2 := (finProdFinEquiv.symm a).1
/-- The row of a basis index. -/
def mtI (a : Fin (2 * (2 * 2))) : Fin 2 := (finProdFinEquiv.symm (finProdFinEquiv.symm a).2).1
/-- The column of a basis index. -/
def mtJ (a : Fin (2 * (2 * 2))) : Fin 2 := (finProdFinEquiv.symm (finProdFinEquiv.symm a).2).2

/-- The integer structure constants of `M_2(ℂ[t]/(t^2))`. -/
def mtZ : Tensor (2 * (2 * 2)) (2 * (2 * 2)) (2 * (2 * 2)) ℤ := fun a b c =>
  if mtJ a = mtI b ∧ mtI c = mtI a ∧ mtJ c = mtJ b ∧ (mtK c : ℕ) = mtK a + mtK b then 1 else 0

theorem mt_cast (a b c : Fin (2 * (2 * 2))) :
    structureTensor (MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 ℂ) a b c =
      (mtZ a b c : ℂ) := by
  obtain ⟨⟨k, e⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective e
  obtain ⟨⟨k', e'⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective e'
  obtain ⟨⟨k'', e''⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨⟨i'', j''⟩, rfl⟩ := finProdFinEquiv.surjective e''
  rw [mt_entry]
  simp only [mtZ, mtK, mtI, mtJ, Equiv.symm_apply_apply]
  split_ifs <;> simp

theorem main  :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 ℂ) (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 ℂ) (Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 ℂ) (Catalogue.matrixMultiplicationOverTruncatedPolynomials 2 2 ℂ)) ≤ 40 := by
  rw [Catalogue.matrixMultiplicationOverTruncatedPolynomials, coordinatePolynomialsIn_mul]
  exact (Tensor.totalComplexity_le_schoolbook mtZ _ mt_cast (by decide)).trans (by decide)

end MatrixAlgebrasOverTruncatedPolynomialRings.R003467