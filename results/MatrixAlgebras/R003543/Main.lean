import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Algebra.QuadraticAlderStrassen
import Mathlib.RingTheory.SimpleRing.Matrix

/-! A straight-line program for the product of two `4 × 4` matrices uses at least `31 = 2 · 16 - 1`
multiplications: a quadratic algorithm for the product on row-major coordinates is one for the
multiplication of the simple algebra `M_4(R)`, and the Alder–Strassen bound applies. -/

namespace MatrixAlgebras.R003543
open OpenTanuki Catalogue

/-- Flattening a square matrix row by row, as a linear map. -/
def vecL (R : Type) [Field R] (n : ℕ) : Matrix (Fin n) (Fin n) R →ₗ[R] (Fin (n * n) → R) where
  toFun A := vecOfMatrix A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reading a vector of length `n²` as a square matrix, row by row. -/
def unvecL (R : Type) [Field R] (n : ℕ) : (Fin (n * n) → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun v := Matrix.of fun i j => v (finProdFinEquiv (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The product of `n × n` matrices in row-major coordinates is the multiplication of `M_n(R)`. -/
theorem mul_eq (R : Type) [Field R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R) :
    LinearMap.mul R (Matrix (Fin n) (Fin n) R) A B =
      unvecL R n (Catalogue.matrixMultiplication R n n n
        (((vecL R n).prodMap (vecL R n)) (A, B)).1 (((vecL R n).prodMap (vecL R n)) (A, B)).2) := by
  have h := Tensor.eval_matMul (R := R) A B
  simp only [LinearMap.prodMap_apply, LinearMap.mul_apply']
  change A * B = unvecL R n (Catalogue.matrixMultiplication R n n n (vecOfMatrix A) (vecOfMatrix B))
  rw [matrixMultiplication, tensorBilin_apply, h]
  ext i j
  change (A * B) i j = vecOfMatrix (A * B) (finProdFinEquiv (i, j))
  simp only [vecOfMatrix, Equiv.symm_apply_apply]

/-- Every straight-line program for the product of `n × n` matrices uses at least `2n² - 1`
multiplications. -/
theorem matMul_lower (R : Type) [Field R] (n : ℕ) (hn : 0 < n) :
    2 * (n * n) - 1 ≤ OpenTanuki.StraightLine.multiplicativeComplexity
      (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R n n n)) := by
  apply le_multiplicativeComplexity_of_forall
  rintro r ⟨u, v, c, hc⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h' := QuadraticAlgorithmWithin.of_kill hc (f' := LinearMap.mul R (Matrix (Fin n) (Fin n) R))
    ((vecL R n).prodMap (vecL R n)) (unvecL R n) (mul_eq R n) ∅ (by simp)
  have h2 := QuadraticAlgorithmWithin.alderStrassen R (Matrix (Fin n) (Fin n) R) h'
  rw [natCard_maximalTwoSidedIdeal_simple, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one] at h2
  simpa using h2

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    31 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R 4 4 4)) := by
  have _hc := hcard
  exact matMul_lower R 4 (by norm_num)

end MatrixAlgebras.R003543