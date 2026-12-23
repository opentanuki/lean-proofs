import OpenTanuki.Border.Flattening
import OpenTanuki.Standard.MatrixMultiplication

/-! Over every field, the multiplication of an `m × 2` matrix by a `2 × p` matrix has border rank
at least `m p`. The third flattening of the tensor contains an identity matrix of size `m p`, given
by the products of the first column of the left factor with the first row of the right factor. -/

namespace MatrixAlgebras.R000148

open OpenTanuki

/-- The columns of the third flattening that pair the entry `(a, 0)` of the left factor with the
entry `(0, c)` of the right factor. -/
private def cols {m n p : ℕ} (hn : 0 < n) (z : Fin (m * p)) : Fin (m * n) × Fin (n * p) :=
  (finProdFinEquiv ((finProdFinEquiv.symm z).1, ⟨0, hn⟩),
    finProdFinEquiv (⟨0, hn⟩, (finProdFinEquiv.symm z).2))

private theorem submatrix_eq_one (F : Type) [Field F] {m n p : ℕ} (hn : 0 < n) :
    (NaturalFlattening.flatThird.toFun (Tensor.matMul (R := F) m n p)).submatrix id (cols hn) =
      1 := by
  funext z z'
  obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective z'
  simp only [Matrix.submatrix_apply, id, cols, Equiv.symm_apply_apply]
  change Tensor.matMul (R := F) m n p (finProdFinEquiv (a', ⟨0, hn⟩))
    (finProdFinEquiv (⟨0, hn⟩, c')) (finProdFinEquiv (a, c)) = _
  rw [Tensor.matMul_apply, Matrix.one_apply]
  by_cases h : a = a' ∧ c = c'
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have hne : finProdFinEquiv (a, c) ≠ finProdFinEquiv (a', c') := by
      intro he
      apply h
      have := finProdFinEquiv.injective he
      simp only [Prod.mk.injEq] at this
      exact this
    simp only [hne, ↓reduceIte]
    rw [ite_eq_right_iff]
    rintro ⟨h1, -, h3⟩
    exact absurd ⟨h1.symm, h3.symm⟩ h

/-- Over every field, the multiplication of an `m × 2` matrix by a `2 × p` matrix has border rank
at least `m p`. -/
theorem main (F : Type) [Field F] (m p : ℕ) :
    m * p ≤ borderRank (Tensor.matMul (R := F) m 2 p) := by
  have h := NaturalFlattening.flatThird.le_borderRank_of_mul_eq_one (Tensor.matMul (R := F) m 2 p)
    id (cols (by norm_num)) 1 (by rw [Matrix.mul_one]; exact submatrix_eq_one F _)
  simpa using h

end MatrixAlgebras.R000148
