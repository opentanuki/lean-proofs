import Catalogue.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! The matrix algebras and their maps: O000100 (Matrix algebras), M000100 (Matrix
multiplication), M000638 (Matrix determinant), and M000639 (Matrix inverse).

The algebra `M_n(R)` is Mathlib's `Matrix (Fin n) (Fin n) R` with the basis of matrix units
`E_11, E_12, …, E_nn` ordered by rows, which `finProdFinEquiv` flattens as `(i, j) ↦ n i + j`,
the row-major order of `vecOfMatrix`. Rectangular matrix multiplication acts on matrices given
by their entries in row-major order and is the bilinear map of the library's tensor `⟨m, n, p⟩`.
The determinant is a polynomial and the inverse a rational map in the entries of the matrix,
the inverse over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The algebra `M_n(R)` of `n × n` matrices over a commutative ring `R`, with the ordinary
matrix product. -/
abbrev MatrixAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  Matrix (Fin n) (Fin n) R

/-- The basis of matrix units `E_11, E_12, …, E_nn` of `M_n(R)`, ordered by rows: the element
with index `n i + j` is `E_{i+1, j+1}`. -/
noncomputable def MatrixAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (n * n)) R (MatrixAlgebras n R) :=
  (Matrix.stdBasis R (Fin n) (Fin n)).reindex finProdFinEquiv

/-- The basis element with index `n i + j` is the matrix unit `E_{i+1, j+1}`. -/
theorem MatrixAlgebras.basis_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    MatrixAlgebras.basis n R (finProdFinEquiv (i, j)) = Matrix.single i j 1 := by
  simp [MatrixAlgebras.basis, Matrix.stdBasis_eq_single]

/-- The coordinate of a matrix at the index `n i + j` is its entry in row `i + 1` and column
`j + 1`. -/
theorem MatrixAlgebras.basis_repr (n : ℕ) (R : Type*) [CommRing R] (M : MatrixAlgebras n R)
    (i j : Fin n) : (MatrixAlgebras.basis n R).repr M (finProdFinEquiv (i, j)) = M i j := by
  simp [MatrixAlgebras.basis, Matrix.stdBasis]

/-- The structure tensor of `M_n(R)` in the basis of matrix units is the matrix multiplication
tensor `⟨n, n, n⟩`. -/
theorem MatrixAlgebras.structureTensor_basis (n : ℕ) (R : Type*) [CommRing R] :
    structureTensor (MatrixAlgebras.basis n R) = Tensor.matMul n n n := by
  funext x y z
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b', c⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective z
  rw [structureTensor_apply, MatrixAlgebras.basis_apply, MatrixAlgebras.basis_apply,
    MatrixAlgebras.basis_repr, Tensor.matMul_apply]
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;> simp [ha, hb, hc]

/-- Matrix multiplication of an `m × n` and an `n × p` matrix, `z_ik := ∑ j, x_ij y_jk`, on
their entries in row-major order: the bilinear map of the tensor `⟨m, n, p⟩`. -/
def matrixMultiplication (R : Type*) [CommRing R] (m n p : ℕ) :
    (Fin (m * n) → R) →ₗ[R] (Fin (n * p) → R) →ₗ[R] (Fin (m * p) → R) :=
  tensorBilin (Tensor.matMul m n p)

/-- The determinant `det X := ∑_π sgn(π) ∏ i, x_{iπ(i)}` of an `n × n` matrix, as a polynomial
in its entries in row-major order. -/
noncomputable def matrixDeterminant (n : ℕ) (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin (n * n)) R :=
  fun _ => (Matrix.of fun i j => X (finProdFinEquiv (i, j))).det

/-- The inverse `X⁻¹ := det(X)⁻¹ adj(X)` of an `n × n` matrix over a field `F`, its entries in
row-major order as rational functions of the entries of `X` in row-major order. -/
noncomputable def matrixInverse (n : ℕ) (F : Type*) [Field F] :
    Fin (n * n) → StraightLine.Division.RatFun (n * n) F :=
  let M : Matrix (Fin n) (Fin n) (StraightLine.Division.RatFun (n * n) F) :=
    Matrix.of fun i j => StraightLine.Division.vars (n * n) F (finProdFinEquiv (i, j))
  vecOfMatrix ((M.det)⁻¹ • M.adjugate)

end Catalogue
