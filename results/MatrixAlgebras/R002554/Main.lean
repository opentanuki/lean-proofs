import Catalogue.Maps.ToeplitzTimesDenseMatrixMultiplication
import OpenTanuki.Bilinear.Quantities
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic

/-! The product of an `n × n` Toeplitz matrix and a dense `n × p` matrix over `ℂ` has border rank at
most `p (2n - 1)`. For each column `k` of the dense factor, the column `k` of the product is the
Toeplitz matrix-vector product, whose entries `∑_j t_{i-j} b_jk` are the coefficients of `x^{i+n-1}` in
`t(x) b_k(x)` with `t(x) := ∑_d t_d x^{d+n-1}` and `b_k(x) := ∑_j b_jk x^{n-1-j}`. Evaluating at the
`2n - 1` nodes `x_l := l`, multiplying, and interpolating gives `2n - 1` products per column. -/

namespace MatrixAlgebras.R002554
open OpenTanuki Catalogue

theorem vand_inv (F : Type*) [Field F] {N : ℕ} (v : Fin N → F) (hv : Function.Injective v) :
    ∃ Cv : Matrix (Fin N) (Fin N) F,
      ∀ e' e : Fin N, ∑ l, Cv e' l * v l ^ (e : ℕ) = if e' = e then 1 else 0 := by
  have hdet : IsUnit (Matrix.vandermonde v).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
  refine ⟨(Matrix.vandermonde v)⁻¹, fun e' e => ?_⟩
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) e') e
  rw [Matrix.mul_apply] at h
  simpa [Matrix.vandermonde_apply, Matrix.one_apply] using h

/-- The coefficient tensor: `t_s b_jk` enters the entry `(i, k)` when `s = i + n - 1 - j`. -/
def T0 (n p : ℕ) : Tensor (2 * n - 1) (n * p) (n * p) ℂ := fun s b o =>
  if (finProdFinEquiv.symm b).2 = (finProdFinEquiv.symm o).2 ∧
      (s : ℕ) = (finProdFinEquiv.symm o).1 + (n - 1) - (finProdFinEquiv.symm b).1 then 1 else 0

theorem tensor_eq (n p : ℕ) : bilinearTensor (Pi.basisFun ℂ (Fin (2 * n - 1))) (Pi.basisFun ℂ (Fin (n * p)))
    (Pi.basisFun ℂ (Fin (n * p))) (toeplitzTimesDenseMatrixMultiplication ℂ n p) = T0 n p := by
  funext s b o
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨i, k'⟩, rfl⟩ := finProdFinEquiv.surjective o
  simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr, toeplitzTimesDenseMatrixMultiplication,
    LinearMap.mk₂_apply, T0, Equiv.symm_apply_apply]
  simp only [vecOfMatrix, denseOfCoords, Matrix.mul_apply, Matrix.of_apply, Equiv.symm_apply_apply,
    Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · by_cases hk : k' = k
    · subst hk
      simp only [and_true, ↓reduceIte, true_and]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (by rw [← h1]) h2
      · exact absurd (Fin.ext h2.symm) h1
      · rfl
    · simp [hk, Ne.symm hk]
  · intro j' _ hj
    simp [hj]
  · simp

theorem rank_le (n p : ℕ) : tensorRank (T0 n p) ≤ p * (2 * n - 1) := by
  have hv : Function.Injective (fun l : Fin (2 * n - 1) => ((l : ℕ) : ℂ)) := by
    intro a b h
    simp only [Nat.cast_inj] at h
    exact Fin.ext h
  obtain ⟨Cv, hCv⟩ := vand_inv ℂ _ hv
  refine tensorRank_le
    { a := fun t s => Cv s (finProdFinEquiv.symm t).2
      b := fun t b => if (finProdFinEquiv.symm b).2 = (finProdFinEquiv.symm t).1 then
        (((finProdFinEquiv.symm t).2 : ℕ) : ℂ) ^ (n - 1 - (finProdFinEquiv.symm b).1) else 0
      c := fun t o => if (finProdFinEquiv.symm o).2 = (finProdFinEquiv.symm t).1 then
        (((finProdFinEquiv.symm t).2 : ℕ) : ℂ) ^ ((finProdFinEquiv.symm o).1 : ℕ) else 0
      coefficients := fun s b o => ?_ }
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨i, k'⟩, rfl⟩ := finProdFinEquiv.surjective o
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, T0]
  have hlt : (i : ℕ) + (n - 1) - j < 2 * n - 1 := by have := i.isLt; have := j.isLt; omega
  by_cases hk : k = k'
  · subst hk
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, true_and]
      have e : ∀ l : Fin (2 * n - 1), Cv s l * (((l : ℕ) : ℂ) ^ (n - 1 - (j : ℕ))) *
          (((l : ℕ) : ℂ) ^ (i : ℕ)) = Cv s l * ((l : ℕ) : ℂ) ^ ((⟨(i : ℕ) + (n - 1) - j, hlt⟩ : Fin _) : ℕ) := by
        intro l
        rw [mul_assoc, ← pow_add]
        congr 2
        simp only
        have := j.isLt
        omega
      simp only [e]
      have h := hCv s ⟨(i : ℕ) + (n - 1) - j, hlt⟩
      simp only [Fin.ext_iff] at h
      exact h.symm
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro b _
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases h1 : k = b
      · subst h1
        simp [Ne.symm hk]
      · simp [h1]

theorem main (n p : ℕ) :
    OpenTanuki.bilinearBorderRank (Catalogue.toeplitzTimesDenseMatrixMultiplication ℂ n p) ≤ (p * (2 * n - 1)) := by
  rw [bilinearBorderRank_eq (Pi.basisFun ℂ (Fin (2 * n - 1))) (Pi.basisFun ℂ (Fin (n * p)))
    (Pi.basisFun ℂ (Fin (n * p))), tensor_eq]
  exact (borderRank_le_tensorRank _).trans (rank_le n p)

end MatrixAlgebras.R002554