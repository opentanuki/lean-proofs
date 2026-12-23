import Catalogue.Maps.MatrixTranspose
import Catalogue.Maps.MatrixTrace
import Catalogue.Maps.MatrixSquaring
import Catalogue.Maps.MatrixCommutator
import Catalogue.Maps.MatrixPower
import Catalogue.Maps.MatrixPermanent
import Catalogue.Maps.MatrixAdjugate
import Catalogue.Maps.CharacteristicPolynomial
import Catalogue.Maps.KroneckerProduct
import Catalogue.Maps.IteratedMatrixMultiplicationPolynomial

/-! Checks of the maps on `M_n(R)` against the records M000634 (Matrix squaring), M000635 (Matrix
commutator), M000636 (Matrix transpose), M000637 (Matrix trace), M001100 (Matrix permanent), M001101
(Matrix adjugate), M001102 (Kronecker product), M001104 (Characteristic polynomial), M001467
(Iterated matrix multiplication polynomial), and M001468 (Matrix power): values at sample `3 × 3`
matrices, and for the power and the iterated product at `2 × 2` matrices with exponent and length
`3`, with the expected values computed outside Lean from the records' formulas (for the
characteristic polynomial, from the sums `e_k` of principal minors). -/

namespace Catalogue.Tests.MatrixMaps

open Catalogue OpenTanuki MvPolynomial

/-- Evaluating the matrix of variables at `x` gives the matrix with the entries `x`. -/
theorem mapMatrix_eval_of (n : ℕ) (x : Fin (n * n) → ℤ) :
    (eval x).mapMatrix (Matrix.of fun i j => (X (finProdFinEquiv (i, j)) : MvPolynomial _ ℤ)) =
      denseOfCoords n n x := by
  ext i j
  simp [denseOfCoords]

example : matrixTranspose 3 ℤ !![2, 0, 1; 1, 3, 2; 1, 1, 4] = !![2, 1, 1; 0, 3, 1; 1, 2, 4] := by
  decide

example : matrixTrace 3 ℤ !![2, 0, 1; 1, 3, 2; 1, 1, 4] = ![9] := by
  decide

example : matrixCommutator 3 ℤ !![3, -1, 2; 5, 0, 1; -2, 4, 1] !![1, 2, 0; -1, 1, 3; 2, 0, 1] =
    !![-5, 6, -5; 11, -3, -1; -8, -2, 8] := by
  decide

example : (fun o => eval ![3, -1, 2, 5, 0, 1, -2, 4, 1] (matrixSquaring 3 ℤ o)) =
    ![0, 5, 7, 13, -1, 11, 12, 6, 1] := by
  have h : (fun o => eval ![3, -1, 2, 5, 0, 1, -2, 4, 1] (matrixSquaring 3 ℤ o)) =
      vecOfMatrix (denseOfCoords 3 3 ![3, -1, 2, 5, 0, 1, -2, 4, 1] *
        denseOfCoords 3 3 ![3, -1, 2, 5, 0, 1, -2, 4, 1]) := by
    funext o
    rw [matrixSquaring_eq, vecOfMatrix, vecOfMatrix, ← Matrix.map_apply (f := eval _),
      ← RingHom.mapMatrix_apply, map_mul]
    erw [mapMatrix_eval_of]
  rw [h]
  decide

example : (fun o => eval ![1, 2, 3, 5] (matrixPower 2 3 ℤ o)) = ![43, 74, 111, 191] := by
  have h : (fun o => eval ![1, 2, 3, 5] (matrixPower 2 3 ℤ o)) =
      vecOfMatrix (denseOfCoords 2 2 ![1, 2, 3, 5] ^ 3) := by
    funext o
    rw [matrixPower, vecOfMatrix, vecOfMatrix, ← Matrix.map_apply (f := eval _),
      ← RingHom.mapMatrix_apply, map_pow]
    erw [mapMatrix_eval_of]
  rw [h]
  decide

example : eval ![3, -1, 2, 5, 0, 1, -2, 4, 1] (matrixPermanent 3 ℤ 0) = 49 := by
  rw [matrixPermanent_eq]
  simp only [map_sum, map_prod, eval_X]
  decide

example : (fun o => eval ![3, -1, 2, 5, 0, 1, -2, 4, 1] (matrixAdjugate 3 ℤ o)) =
    ![-4, 9, -1, -7, 7, 7, 20, -10, 5] := by
  have h : (fun o => eval ![3, -1, 2, 5, 0, 1, -2, 4, 1] (matrixAdjugate 3 ℤ o)) =
      vecOfMatrix (denseOfCoords 3 3 ![3, -1, 2, 5, 0, 1, -2, 4, 1]).adjugate := by
    funext o
    rw [matrixAdjugate, vecOfMatrix, vecOfMatrix, ← Matrix.map_apply (f := eval _),
      ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
    erw [mapMatrix_eval_of]
  rw [h]
  decide

example : kroneckerProduct ℤ 2 2 2 3 ![1, 2, 3, 4] ![0, 5, -1, 6, 7, 2] =
    ![0, 5, -1, 0, 10, -2, 6, 7, 2, 12, 14, 4, 0, 15, -3, 0, 20, -4, 18, 21, 6, 24, 28, 8] := by
  decide

example : eval ![1, 2, 3, 4, 0, 1, 5, -2, 2, -1, 1, 3]
    (iteratedMatrixMultiplicationPolynomial 2 3 ℤ (by norm_num) 0) = 17 := by
  simp only [iteratedMatrixMultiplicationPolynomial]
  rw [← Matrix.map_apply (f := eval _), ← RingHom.mapMatrix_apply, map_list_prod, List.map_ofFn]
  have hs (s : Fin 3) : (eval ![1, 2, 3, 4, 0, 1, 5, -2, 2, -1, 1, 3]).mapMatrix
      (Matrix.of fun i j => (X (finProdFinEquiv (s, finProdFinEquiv (i, j))) :
        MvPolynomial (Fin (3 * (2 * 2))) ℤ)) =
      Matrix.of fun i j => ![1, 2, 3, 4, 0, 1, 5, -2, 2, -1, 1, 3]
        (finProdFinEquiv (s, finProdFinEquiv (i, j))) := by
    ext i j
    simp
  simp only [Function.comp_def, hs]
  decide

/-- For a `3 × 3` matrix over `ℤ`, the coefficient of `t` in the characteristic polynomial is
`det(I - N) - 1 - c_2 - c_0`. -/
theorem charpoly_coeff_one (N : Matrix (Fin 3) (Fin 3) ℤ) :
    N.charpoly.coeff 1 = (1 - N).det - 1 - N.charpoly.coeff 2 - N.charpoly.coeff 0 := by
  have hdeg : N.charpoly.natDegree = 3 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h3 : N.charpoly.coeff 3 = 1 := by
    have h := (Matrix.charpoly_monic N).leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg] at h
  have h1 := Matrix.eval_charpoly N 1
  rw [Polynomial.eval_eq_sum_range, hdeg] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_pow, mul_one, zero_add, h3] at h1
  rw [show (Matrix.scalar (Fin 3) (1 : ℤ)) = 1 from rfl] at h1
  linarith

example : (fun k => eval ![3, -1, 2, 5, 0, 1, -2, 4, 1] (characteristicPolynomial 3 ℤ k)) =
    ![-35, 8, -4] := by
  have hmap (k : Fin 3) : eval ![3, -1, 2, 5, 0, 1, -2, 4, 1] (characteristicPolynomial 3 ℤ k) =
      (denseOfCoords 3 3 ![3, -1, 2, 5, 0, 1, -2, 4, 1]).charpoly.coeff k := by
    rw [characteristicPolynomial, ← Polynomial.coeff_map, ← Matrix.charpoly_map,
      ← RingHom.mapMatrix_apply]
    erw [mapMatrix_eval_of]
  have h2 := Matrix.trace_eq_neg_charpoly_coeff (denseOfCoords 3 3 ![3, -1, 2, 5, 0, 1, -2, 4, 1])
  have h0 := Matrix.det_eq_sign_charpoly_coeff (denseOfCoords 3 3 ![3, -1, 2, 5, 0, 1, -2, 4, 1])
  have h1 := charpoly_coeff_one (denseOfCoords 3 3 ![3, -1, 2, 5, 0, 1, -2, 4, 1])
  simp only [Fintype.card_fin] at h2 h0
  have ht : (denseOfCoords 3 3 ![3, -1, 2, 5, 0, 1, -2, 4, 1]).trace = 4 := by decide
  have hd : (denseOfCoords 3 3 ![3, -1, 2, 5, 0, 1, -2, 4, 1]).det = 35 := by
    rw [Matrix.det_fin_three]
    decide
  have hd1 : (1 - denseOfCoords 3 3 ![3, -1, 2, 5, 0, 1, -2, 4, 1]).det = -30 := by
    rw [Matrix.det_fin_three]
    decide
  funext k
  fin_cases k <;> simp only [hmap] <;> norm_num at h0 h1 h2 ⊢ <;> linarith

end Catalogue.Tests.MatrixMaps
