import OpenTanuki.Tensor.Basic
import OpenTanuki.Tensor.SparseDecomposition
import OpenTanuki.Tensor.Transform
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Fin.Basic

/-! The matrix multiplication tensor `⟨m, n, p⟩`. A matrix is flattened row by row through
`finProdFinEquiv`. The tensor has coefficient one at `((a, b), (b, c), (a, c))` and zero
elsewhere, and its bilinear map is the product of an `m × n` and an `n × p` matrix.
Its sparse slices list those coefficients for use with the decomposition checker. -/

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

/-- The entries of each first-mode slice of the matrix multiplication tensor. -/
def matMulSparse (m n p : ℕ) (x : Fin (m * n)) : SparseDecomposition.Slice (n * p) (m * p) R :=
  let ab := finProdFinEquiv.symm x
  (List.finRange p).map fun c => ((finProdFinEquiv (ab.2, c), finProdFinEquiv (ab.1, c)), 1)

/-- The sparse slices give the matrix multiplication tensor. -/
theorem toTensor_matMulSparse (m n p : ℕ) :
    SparseDecomposition.toTensor (matMulSparse (R := R) m n p) = matMul m n p := by
  funext x y z
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b', c⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp only [SparseDecomposition.toTensor, SparseDecomposition.coefficient, matMulSparse,
    Equiv.symm_apply_apply, List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    matMul_apply, Prod.mk.injEq, Equiv.apply_eq_iff_eq]
  rw [Finset.sum_eq_single c]
  · simp [and_left_comm, and_comm]
  · intro c'' _ hc
    simp [hc]
  · simp

private theorem sum_fin_mul {k l : ℕ} (g : Fin (k * l) → R) :
    ∑ i, g i = ∑ a, ∑ b, g (finProdFinEquiv (a, b)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

/-- A first-mode slice of the restricted multiplication tensor acts by the selected matrix
on each column. -/
theorem matMul_mapFirst_apply {d : ℕ} (M : Matrix (Fin d) (Fin (m * n)) R)
    (i : Fin d) (a : Fin m) (b : Fin n) (c c' : Fin p) :
    ((matMul m n p).mapFirst M) i (finProdFinEquiv (b, c)) (finProdFinEquiv (a, c')) =
      if c = c' then M i (finProdFinEquiv (a, b)) else 0 := by
  rw [Tensor.mapFirst, sum_fin_mul]
  by_cases hc : c = c'
  · simp [hc, ite_and, mul_ite]
  · simp [hc]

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
