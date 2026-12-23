import Catalogue.Maps.IteratedMatrixMultiplication

/-! Checks of the definition of M001466 against the record: the record's formula
`z_{ij} = ∑ k_1, k_2, x^{(1)}_{i k_1} x^{(2)}_{k_1 k_2} x^{(3)}_{k_2 j}` for `d = 3` and every `n`,
the value at three `2 × 2` integer matrices of the product computed outside Lean,
`(1 2; 3 4)(0 1; 5 -2)(2 -1; 1 3) = (17 -19; 35 -35)`, the case `d = 1`, where the map is the
identity of the entries, and the case `d = 2`, where it is the library's product `⟨n, n, n⟩`. -/

namespace Catalogue.Tests.IteratedMatrixMultiplication

open Catalogue OpenTanuki MvPolynomial

/-- The variable `x^{(s)}_{ij}`, the entry `(i, j)` of the factor `X_{s+1}`. -/
noncomputable def entry {n d : ℕ} (R : Type*) [CommRing R] (s : Fin d) (i j : Fin n) :
    MvPolynomial (Fin (d * (n * n))) R :=
  X (finProdFinEquiv (s, finProdFinEquiv (i, j)))

/-- For `d = 3`, `z_{ij} = ∑ k_1, k_2, x^{(1)}_{i k_1} x^{(2)}_{k_1 k_2} x^{(3)}_{k_2 j}`. -/
example (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    iteratedMatrixMultiplication n 3 R (finProdFinEquiv (i, j)) =
      ∑ k₁ : Fin n, ∑ k₂ : Fin n, entry R 0 i k₁ * entry R 1 k₁ k₂ * entry R 2 k₂ j := by
  simp only [iteratedMatrixMultiplication, vecOfMatrix, Equiv.symm_apply_apply, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Matrix.mul_apply, Matrix.of_apply,
    Finset.mul_sum, entry]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

/-- The product `(1 2; 3 4)(0 1; 5 -2)(2 -1; 1 3) = (17 -19; 35 -35)`. -/
example (k : Fin 4) : eval ![1, 2, 3, 4, 0, 1, 5, -2, 2, -1, 1, 3]
    (iteratedMatrixMultiplication 2 3 ℤ k) = ![17, -19, 35, -35] k := by
  simp only [iteratedMatrixMultiplication, vecOfMatrix, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
    map_add, map_mul, eval_X]
  revert k
  decide

/-- For `d = 2` the map is the product `⟨n, n, n⟩` of the library: at the point that holds the
entries of `A` and then those of `B`, it takes the value `(matMul n n n).eval A B`. -/
example (n : ℕ) (R : Type*) [CommRing R] (A B : Matrix (Fin n) (Fin n) R) (o : Fin (n * n)) :
    eval (fun v : Fin (2 * (n * n)) => ![vecOfMatrix A, vecOfMatrix B] (finProdFinEquiv.symm v).1
        (finProdFinEquiv.symm v).2) (iteratedMatrixMultiplication n 2 R o) =
      (Tensor.matMul n n n).eval (vecOfMatrix A) (vecOfMatrix B) o := by
  rw [Tensor.eval_matMul]
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective o
  simp only [iteratedMatrixMultiplication, vecOfMatrix, Equiv.symm_apply_apply, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Matrix.mul_apply, Matrix.of_apply,
    map_sum, map_mul, eval_X, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- For `d = 1` the map is the identity of the entries of `X_1`. -/
example (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    iteratedMatrixMultiplication n 1 R (finProdFinEquiv (i, j)) = entry R 0 i j := by
  simp [iteratedMatrixMultiplication, vecOfMatrix, entry]

end Catalogue.Tests.IteratedMatrixMultiplication
