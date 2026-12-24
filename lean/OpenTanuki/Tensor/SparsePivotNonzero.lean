import OpenTanuki.Tensor.SparsePivot

/-! Successive sparse pivots in an integer minor certify a rank lower bound over every field in
which the pivots are nonzero, not only for unit pivots `±1`. -/

namespace OpenTanuki

open Finset Matrix

/-- Successive sparse pivots in an integer minor whose images in a field are nonzero give a rank
lower bound after casting to that field. -/
theorem le_rank_of_int_sparse_pivots_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ] {q : ℕ}
    (A : Matrix ι κ ℤ) (p : Fin q → ι) (s : Fin q → κ) (F : Type*) [Field F]
    (hunit : ∀ i, (A (p i) (s i) : F) ≠ 0)
    (hz : ∀ i, (∀ j, i < j → A (p i) (s j) = 0) ∨ (∀ j, i < j → A (p j) (s i) = 0)) :
    q ≤ (A.map (Int.castRingHom F)).rank := by
  apply le_rank_of_det_submatrix_ne_zero _ p s
  rw [det_eq_prod_diagonal_of_sparse_pivots]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => hunit i
  · intro i
    exact (hz i).imp (fun hi j hj => by simp [Matrix.submatrix_apply, Matrix.map_apply, hi j hj])
      (fun hi j hj => by simp [Matrix.submatrix_apply, Matrix.map_apply, hi j hj])

end OpenTanuki
