import OpenTanuki.Tensor.Flattening

/-! A minor can be certified by successively expanding along a row or column with a
single pivot. Integer pivots equal to `1` or `-1` transfer the certificate to any field. -/

namespace OpenTanuki

open Finset Matrix

variable {R : Type*} [CommRing R]

/-- A square matrix whose successive leading rows or columns are supported at the pivot
has determinant equal to the product of the diagonal. -/
theorem det_eq_prod_diagonal_of_sparse_pivots {q : ℕ} (A : Matrix (Fin q) (Fin q) R)
    (h : ∀ i, (∀ j, i < j → A i j = 0) ∨ (∀ j, i < j → A j i = 0)) :
    A.det = ∏ i, A i i := by
  induction q with
  | zero => simp
  | succ q ih =>
    let B := A.submatrix Fin.succ Fin.succ
    have hB : ∀ i : Fin q, (∀ j, i < j → B i j = 0) ∨ (∀ j, i < j → B j i = 0) := by
      intro i
      exact (h i.succ).imp (fun H j hj => H j.succ (Fin.succ_lt_succ_iff.mpr hj))
        (fun H j hj => H j.succ (Fin.succ_lt_succ_iff.mpr hj))
    have hlead : A.det = A 0 0 * B.det := by
      rcases h 0 with hr | hc
      · rw [Matrix.det_succ_row_zero, sum_eq_single 0]
        · simp [B, Fin.succAbove_zero]
        · intro j _ hj
          rw [hr j (Fin.pos_iff_ne_zero.mpr hj), mul_zero, zero_mul]
        · simp
      · rw [Matrix.det_succ_column_zero, sum_eq_single 0]
        · simp [B, Fin.succAbove_zero]
        · intro j _ hj
          rw [hc j (Fin.pos_iff_ne_zero.mpr hj), mul_zero, zero_mul]
        · simp
    rw [hlead, ih B hB, Fin.prod_univ_succ]
    rfl

/-- Successive sparse unit pivots in an integer minor give a rank lower bound after
casting to any field. -/
theorem le_rank_of_int_sparse_pivots {ι κ : Type*} [Fintype ι] [Fintype κ] {q : ℕ}
    (A : Matrix ι κ ℤ) (p : Fin q → ι) (s : Fin q → κ)
    (hunit : ∀ i, A (p i) (s i) = 1 ∨ A (p i) (s i) = -1)
    (hz : ∀ i, (∀ j, i < j → A (p i) (s j) = 0) ∨ (∀ j, i < j → A (p j) (s i) = 0))
    (F : Type*) [Field F] : q ≤ (A.map (Int.castRingHom F)).rank := by
  apply le_rank_of_det_submatrix_ne_zero _ p s
  rw [det_eq_prod_diagonal_of_sparse_pivots]
  · refine prod_ne_zero_iff.mpr fun i _ => ?_
    change (A (p i) (s i) : F) ≠ 0
    rcases hunit i with h | h <;> simp [h]
  · intro i
    exact (hz i).imp (fun hi j hj => by simp [Matrix.submatrix_apply, Matrix.map_apply, hi j hj])
      (fun hi j hj => by simp [Matrix.submatrix_apply, Matrix.map_apply, hi j hj])

end OpenTanuki
