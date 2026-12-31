import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Algebra.QuadraticAlderStrassen
import Mathlib.RingTheory.SimpleRing.Matrix

/-! A straight-line program for the product of a `3 × 4` and a `4 × 4` matrix uses at least `16`
multiplications. Padding two `3 × 3` matrices with a zero column, respectively a zero row and
column, and keeping the first three columns of the product turns a quadratic algorithm for the
`3 × 4` by `4 × 4` product into one for the multiplication of the simple algebra `M_3(R)`, and the
Alder–Strassen bound gives `2 · 9 - 1 = 17` products. -/

namespace MatrixAlgebras.R002122
open OpenTanuki Catalogue

/-- A `3 × 3` matrix padded with a zero fourth column. -/
def padCol {R : Type} [Field R] (A : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 4) R :=
  Matrix.of fun i j => if h : (j : ℕ) < 3 then A i ⟨j, h⟩ else 0

/-- A `3 × 3` matrix padded with a zero fourth row and column. -/
def padBoth {R : Type} [Field R] (B : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j => if h : (i : ℕ) < 3 ∧ (j : ℕ) < 3 then B ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The padded product agrees with the product on the first three columns. -/
theorem padCol_mul_padBoth {R : Type} [Field R] (A B : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    (padCol A * padBoth B) i (Fin.castSucc j) = (A * B) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [padCol, padBoth, Fin.is_lt]

/-- Padding the first factor, as a linear map to row-major coordinates. -/
def padColL (R : Type) [Field R] : Matrix (Fin 3) (Fin 3) R →ₗ[R] (Fin (3 * 4) → R) where
  toFun A := vecOfMatrix (padCol A)
  map_add' A B := by
    funext x
    simp only [vecOfMatrix, padCol, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c A := by
    funext x
    simp only [vecOfMatrix, padCol, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply,
      RingHom.id_apply]
    split_ifs <;> simp

/-- Padding the second factor, as a linear map to row-major coordinates. -/
def padBothL (R : Type) [Field R] : Matrix (Fin 3) (Fin 3) R →ₗ[R] (Fin (4 * 4) → R) where
  toFun B := vecOfMatrix (padBoth B)
  map_add' A B := by
    funext x
    simp only [vecOfMatrix, padBoth, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c A := by
    funext x
    simp only [vecOfMatrix, padBoth, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply,
      RingHom.id_apply]
    split_ifs <;> simp

/-- The first three columns of a `3 × 4` matrix in row-major coordinates. -/
def cutL (R : Type) [Field R] : (Fin (3 * 4) → R) →ₗ[R] Matrix (Fin 3) (Fin 3) R where
  toFun v := Matrix.of fun i j => v (finProdFinEquiv (i, Fin.castSucc j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The multiplication of `M_3(R)` through the `3 × 4` by `4 × 4` product. -/
theorem mul_eq (R : Type) [Field R] (A B : Matrix (Fin 3) (Fin 3) R) :
    LinearMap.mul R (Matrix (Fin 3) (Fin 3) R) A B =
      cutL R (Catalogue.matrixMultiplication R 3 4 4
        (((padColL R).prodMap (padBothL R)) (A, B)).1
        (((padColL R).prodMap (padBothL R)) (A, B)).2) := by
  simp only [LinearMap.prodMap_apply, LinearMap.mul_apply']
  change A * B = cutL R (Catalogue.matrixMultiplication R 3 4 4 (vecOfMatrix (padCol A))
    (vecOfMatrix (padBoth B)))
  rw [matrixMultiplication, tensorBilin_apply, Tensor.eval_matMul]
  ext i j
  change (A * B) i j = vecOfMatrix (padCol A * padBoth B) (finProdFinEquiv (i, Fin.castSucc j))
  simp only [vecOfMatrix, Equiv.symm_apply_apply]
  exact (padCol_mul_padBoth A B i j).symm

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    16 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R 3 4 4)) := by
  have _hc := hcard
  apply le_multiplicativeComplexity_of_forall
  rintro r ⟨u, v, c, hc⟩
  have h' := QuadraticAlgorithmWithin.of_kill hc (f' := LinearMap.mul R (Matrix (Fin 3) (Fin 3) R))
    ((padColL R).prodMap (padBothL R)) (cutL R) (mul_eq R) ∅ (by simp)
  have h2 := QuadraticAlgorithmWithin.alderStrassen R (Matrix (Fin 3) (Fin 3) R) h'
  rw [natCard_maximalTwoSidedIdeal_simple, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one] at h2
  simp at h2
  omega

end MatrixAlgebras.R002122