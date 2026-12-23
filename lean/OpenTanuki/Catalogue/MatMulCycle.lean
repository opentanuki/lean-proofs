import OpenTanuki.Standard.MatrixMultiplication
import OpenTanuki.Tensor.KroneckerTransform

/-! Cyclic symmetry of matrix multiplication. Cycling the modes of `⟨m, n, p⟩` and transposing
the row-major indices of its last two modes gives `⟨n, p, m⟩`, so the two tensors have the same
rank. -/

namespace OpenTanuki

namespace Tensor

variable {R : Type*} [CommRing R]

/-- Transposition of the row-major indices of an `a × b` array. -/
def rowMajorTranspose (a b : ℕ) : Fin (a * b) ≃ Fin (b * a) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

theorem matMul_cycle_reindex (m n p : ℕ) :
    ((matMul m n p : Tensor _ _ _ R).cycle).reindex id (rowMajorTranspose p m)
      (rowMajorTranspose n m) = matMul n p m := by
  funext x y z
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j', o⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨i', o'⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp [reindex, cycle, rowMajorTranspose, matMul_apply, and_left_comm, and_comm, eq_comm]

/-- The tensors `⟨m, n, p⟩` and `⟨n, p, m⟩` have the same rank. -/
theorem tensorRank_matMul_cycle (m n p : ℕ) :
    tensorRank (matMul n p m : Tensor _ _ _ R) = tensorRank (matMul m n p : Tensor _ _ _ R) := by
  rw [← matMul_cycle_reindex m n p]
  exact (tensorRank_reindex_eq _ (Equiv.refl _) _ _).trans (tensorRank_cycle _)

end Tensor

end OpenTanuki
