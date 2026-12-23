import Catalogue.Support.Matrices

/-! The Toeplitz times dense matrix multiplication: M000218 (Toeplitz times dense matrix
multiplication). The diagonal value `t_d`, `1 - n ≤ d ≤ n - 1`, is the coordinate with index
`d + n - 1` of the first input, so that the entry of the Toeplitz matrix in row `i` and column `j`
(from `0`) has index `i + n - 1 - j`. -/

namespace Catalogue

open OpenTanuki

/-- The product `C := TB` of the `n × n` Toeplitz matrix `T` with `T_ij = t_{i-j}` over `R`, given
by its diagonal values `t_{1-n}, …, t_{n-1}` in increasing order of `d`, and a dense `n × p` matrix
`B`, given by its entries in row-major order: the entries `C_ik = ∑ j, t_{i-j} b_jk` in row-major
order. -/
def toeplitzTimesDenseMatrixMultiplication (R : Type*) [CommRing R] (n p : ℕ) :
    (Fin (2 * n - 1) → R) →ₗ[R] (Fin (n * p) → R) →ₗ[R] (Fin (n * p) → R) :=
  LinearMap.mk₂ R
    (fun t b => vecOfMatrix ((Matrix.of fun i j : Fin n => t ⟨i + (n - 1) - j, by omega⟩) *
      denseOfCoords n p b))
    (fun t t' b => by
      funext o
      simp [vecOfMatrix, Matrix.mul_apply, denseOfCoords, add_mul, Finset.sum_add_distrib])
    (fun c t b => by
      funext o
      simp [vecOfMatrix, Matrix.mul_apply, denseOfCoords, Finset.mul_sum, mul_assoc])
    (fun t b b' => by
      funext o
      simp [vecOfMatrix, Matrix.mul_apply, denseOfCoords, mul_add, Finset.sum_add_distrib])
    (fun c t b => by
      funext o
      simp [vecOfMatrix, Matrix.mul_apply, denseOfCoords, Finset.mul_sum, mul_left_comm])

end Catalogue
