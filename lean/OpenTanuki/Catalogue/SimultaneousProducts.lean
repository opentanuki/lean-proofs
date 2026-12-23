import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Algebra.Wedderburn
import Mathlib.RingTheory.SimpleRing.Matrix

/-! Simultaneous multiplication of `p` independent pairs of `q × q` matrices. Its tensor is the
structure tensor of the product of `p` copies of the matrix algebra, so the Alder–Strassen bound
for products of simple algebras gives the rank lower bound `p (2q² - 1)`. -/

namespace OpenTanuki

open Module

namespace Tensor

/-- The multiplication of `p` independent pairs of `q × q` matrices. Each input and the output
list the `p` matrices in order, each by its entries in row-major order. -/
def simMatMul (R : Type*) [CommRing R] (p q : ℕ) :
    Tensor (p * (q * q)) (p * (q * q)) (p * (q * q)) R := fun x y z =>
  if (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm z).1 ∧
      (finProdFinEquiv.symm y).1 = (finProdFinEquiv.symm z).1 then
    matMul q q q (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2 (finProdFinEquiv.symm z).2
  else 0

end Tensor

variable (R : Type*) [CommRing R]

/-- The structure tensor of the matrix algebra in the basis of matrix units, ordered by rows, is
the matrix multiplication tensor. -/
theorem structureTensor_matrix (n : ℕ) :
    structureTensor ((Matrix.stdBasis R (Fin n) (Fin n)).reindex finProdFinEquiv) =
      Tensor.matMul n n n := by
  funext x y z
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b', c⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp only [structureTensor_apply, Basis.repr_reindex_apply, Basis.reindex_apply,
    Equiv.symm_apply_apply, Matrix.stdBasis_eq_single, Tensor.matMul_apply]
  have hrepr (M : Matrix (Fin n) (Fin n) R) :
      (Matrix.stdBasis R (Fin n) (Fin n)).repr M (a', c') = M a' c' := by
    simp [Matrix.stdBasis, Pi.basis_repr]
  rw [hrepr]
  by_cases h : b = b'
  · subst b'
    rw [Matrix.single_mul_single_same]
    simp [Matrix.single]
  · simp [Matrix.single_mul_single_of_ne _ _ _ _ h, h]

/-- The rank of a product of `p` copies of the `q × q` matrix algebra is the rank of the
simultaneous product of `p` pairs of `q × q` matrices. -/
theorem algebraRank_pi_matrix_eq [StrongRankCondition R] (p q : ℕ) :
    algebraRank R (Fin p → Matrix (Fin q) (Fin q) R) = tensorRank (Tensor.simMatMul R p q) := by
  classical
  let s : Basis (Fin (q * q)) R (Matrix (Fin q) (Fin q) R) :=
    (Matrix.stdBasis R (Fin q) (Fin q)).reindex finProdFinEquiv
  let e : (Σ _ : Fin p, Fin (q * q)) ≃ Fin (p * (q * q)) :=
    (Equiv.sigmaEquivProd (Fin p) (Fin (q * q))).trans finProdFinEquiv
  rw [algebraRank_eq ((Pi.basis fun _ : Fin p => s).reindex e)]
  congr 1
  funext x y z
  obtain ⟨⟨t, i⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨u, j⟩, rfl⟩ := e.surjective y
  obtain ⟨⟨v, o⟩, rfl⟩ := e.surjective z
  have hm := congrFun (congrFun (congrFun (structureTensor_matrix R q) i) j) o
  simp only [structureTensor_apply] at hm
  have he (t : Fin p) (i : Fin (q * q)) : finProdFinEquiv.symm (e ⟨t, i⟩) = (t, i) := by
    simp [e]
  simp only [structureTensor_apply, Basis.repr_reindex_apply, Basis.reindex_apply,
    Equiv.symm_apply_apply, Pi.basis_apply, Pi.basis_repr, Tensor.simMatMul, he, Pi.mul_apply]
  by_cases htv : t = v
  · subst htv
    by_cases huv : u = t
    · subst huv
      simpa only [Pi.single_eq_same, and_self, ite_true] using hm
    · simp [huv]
  · simp [htv]

/-- Over every field, `p` independent products of `q × q` matrices with `q ≥ 1` have rank at
least `p (2q² - 1)`. -/
theorem le_tensorRank_simMatMul (F : Type*) [Field F] (p q : ℕ) (hq : 1 ≤ q) :
    p * (2 * q ^ 2 - 1) ≤ tensorRank (Tensor.simMatMul F p q) := by
  have : NeZero q := ⟨by omega⟩
  have h := sum_simple_algebraRank_le F (fun _ : Fin p => Matrix (Fin q) (Fin q) F)
  rw [algebraRank_pi_matrix_eq] at h
  simpa [Module.finrank_matrix, sq, mul_comm] using h

end OpenTanuki
