import Catalogue.MatrixAlgebras

/-! Matrix squaring: M000634 (Matrix squaring). Its coordinates are the polynomials of
`diagonalPolynomial` for the product of `M_n(R)` in the basis of matrix units ordered by rows, and
`matrixSquaring_eq` writes them as the entries of `XX` for the matrix `X` of variables. -/

namespace Catalogue

open OpenTanuki MvPolynomial

/-- Matrix squaring `X ↦ Z := XX` on `M_n(R)`: the entries of `Z` in row-major order as polynomials
in the entries of `X` in row-major order. -/
noncomputable def matrixSquaring (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin (n * n)) R :=
  diagonalPolynomial (MatrixAlgebras.basis n R) (MatrixAlgebras.basis n R)
    (LinearMap.mul R (MatrixAlgebras n R))

/-- The coordinates of matrix squaring are the entries of `XX` for the matrix `X` whose entry
`(i, j)` is the variable `X (n i + j)`. -/
theorem matrixSquaring_eq (n : ℕ) (R : Type*) [CommRing R] :
    matrixSquaring n R =
      vecOfMatrix ((Matrix.of fun i j => X (finProdFinEquiv (i, j))) *
        Matrix.of fun i j => (X (finProdFinEquiv (i, j)) : MvPolynomial (Fin (n * n)) R)) := by
  funext o
  obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective o
  have hT : bilinearTensor (MatrixAlgebras.basis n R) (MatrixAlgebras.basis n R)
      (MatrixAlgebras.basis n R) (LinearMap.mul R (MatrixAlgebras n R)) = Tensor.matMul n n n :=
    MatrixAlgebras.structureTensor_basis n R
  simp only [matrixSquaring, diagonalPolynomial, hT]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [← finProdFinEquiv.sum_comp (fun j => C (Tensor.matMul n n n _ j _) * _ * X j),
    Fintype.sum_prod_type]
  simp only [vecOfMatrix, Matrix.mul_apply, Matrix.of_apply, Equiv.symm_apply_apply,
    Tensor.matMul_apply, ite_and, apply_ite (C : R →+* MvPolynomial (Fin (n * n)) R), map_one,
    map_zero, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_eq_single a (fun x hx => by simp [hx])]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single j (fun x hx => by simp [Ne.symm hx]),
    Fintype.sum_eq_single c (fun x hx => by simp [hx])]
  simp

end Catalogue
