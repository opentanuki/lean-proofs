import OpenTanuki.Tensor.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Fin.Basic

/-! The matrix multiplication tensor `⟨m, n, p⟩`. A matrix is flattened row by row through
`finProdFinEquiv`. The tensor has coefficient one at `((a, b), (b, c), (a, c))` and zero
elsewhere, and its bilinear map is the product of an `m × n` and an `n × p` matrix. -/

namespace OpenTanuki

open Finset

variable {R : Type*} [CommRing R] {m n p : ℕ}

/-- A matrix flattened to a vector, row by row. -/
def vecOfMatrix (A : Matrix (Fin m) (Fin n) R) : Vec (m * n) R :=
  fun x => A (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2

namespace Tensor

/-- The matrix multiplication tensor `⟨m, n, p⟩`. -/
def matMul (m n p : ℕ) : Tensor (m * n) (n * p) (m * p) R := fun x y z =>
  if (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm z).1 ∧
      (finProdFinEquiv.symm x).2 = (finProdFinEquiv.symm y).1 ∧
      (finProdFinEquiv.symm y).2 = (finProdFinEquiv.symm z).2 then 1 else 0

@[simp] theorem matMul_apply (a a' : Fin m) (b b' : Fin n) (c c' : Fin p) :
    (matMul m n p : Tensor _ _ _ R) (finProdFinEquiv (a, b)) (finProdFinEquiv (b', c))
      (finProdFinEquiv (a', c')) = if a = a' ∧ b = b' ∧ c = c' then 1 else 0 := by
  simp [matMul]

private theorem sum_fin_mul {k l : ℕ} (g : Fin (k * l) → R) :
    ∑ i, g i = ∑ a, ∑ b, g (finProdFinEquiv (a, b)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

/-- The bilinear map of `⟨m, n, p⟩` is matrix multiplication. -/
theorem eval_matMul (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    (matMul m n p).eval (vecOfMatrix A) (vecOfMatrix B) = vecOfMatrix (A * B) := by
  funext z
  obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp only [Tensor.eval]
  rw [sum_fin_mul]
  simp_rw [sum_fin_mul (k := n) (l := p)]
  simp [vecOfMatrix, Matrix.mul_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

end Tensor

end OpenTanuki
