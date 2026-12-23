import Catalogue.MatrixAlgebras
import OpenTanuki.Catalogue.SimultaneousProducts

/-! The products of matrix algebras and their maps: O000106 (Products of matrix algebras), M000305
(Multiplication in products of matrix algebras), M000655 (Squaring in products of matrix algebras),
M000656 (Commutator in products of matrix algebras), M000101 (Simultaneous square matrix
multiplication), M001000 (Simultaneous multiplication of matrices whose side is a power), and
M001001 (Multiplication in products of scalar and two by two matrix algebras).

The algebra `M_{n_1}(R) × ⋯ × M_{n_k}(R)` is the product
`(l : Fin k) → Matrix (Fin (n l)) (Fin (n l)) R` of Mathlib's matrix algebras, with the basis of
matrix units ordered first by factor and then by rows, indexed through `finSigmaFinEquiv`. The
record asks for positive sizes; the definitions also cover sizes `0`. The simultaneous products are
the bilinear maps of the library's tensor `Tensor.simMatMul`, on the entries of the `p` matrices one
after another, each in row-major order. -/

namespace Catalogue

open OpenTanuki Module

/-- The algebra `M_{n_1}(R) × ⋯ × M_{n_k}(R)` of `k`-tuples of square matrices of the sizes `n l`
over a commutative ring `R`, multiplied factor by factor. -/
abbrev ProductsOfMatrixAlgebras (k : ℕ) (n : Fin k → ℕ) (R : Type*) [CommRing R] : Type _ :=
  (l : Fin k) → Matrix (Fin (n l)) (Fin (n l)) R

/-- The basis of matrix units of the factors, ordered first by factor and then by rows: counting
factors, rows, and columns from `0`, the element with index `n_0² + ⋯ + n_{l-1}² + n_l i + j` is the
matrix unit `E_ij` of the factor `l`. -/
noncomputable def ProductsOfMatrixAlgebras.basis (k : ℕ) (n : Fin k → ℕ) (R : Type*)
    [CommRing R] : Basis (Fin (∑ l, n l * n l)) R (ProductsOfMatrixAlgebras k n R) :=
  (Pi.basis fun l => MatrixAlgebras.basis (n l) R).reindex finSigmaFinEquiv

/-- The basis element of the index of `(l, n_l i + j)` is the tuple with the matrix unit `E_ij` in
the factor `l` and zero in the others. -/
theorem ProductsOfMatrixAlgebras.basis_apply (k : ℕ) (n : Fin k → ℕ) (R : Type*) [CommRing R]
    (l : Fin k) (i j : Fin (n l)) :
    ProductsOfMatrixAlgebras.basis k n R (finSigmaFinEquiv ⟨l, finProdFinEquiv (i, j)⟩) =
      Pi.single l (Matrix.single i j 1) := by
  rw [ProductsOfMatrixAlgebras.basis, Basis.reindex_apply, Equiv.symm_apply_apply,
    Pi.basis_apply, MatrixAlgebras.basis_apply]

/-- The coordinate of index `n_0² + ⋯ + n_{l-1}² + n_l i + j` of a tuple is the entry `(i, j)` of
its factor `l`, counting from `0`. -/
theorem ProductsOfMatrixAlgebras.basis_repr (k : ℕ) (n : Fin k → ℕ) (R : Type*) [CommRing R]
    (x : ProductsOfMatrixAlgebras k n R) (l : Fin k) (i j : Fin (n l)) :
    (ProductsOfMatrixAlgebras.basis k n R).repr x (finSigmaFinEquiv ⟨l, finProdFinEquiv (i, j)⟩) =
      x l i j := by
  rw [ProductsOfMatrixAlgebras.basis, Basis.repr_reindex_apply, Equiv.symm_apply_apply,
    Pi.basis_repr, MatrixAlgebras.basis_repr]

/-- The coordinates of a tuple are the entries of its factors, one factor after another, each in
row-major order. -/
theorem ProductsOfMatrixAlgebras.basis_repr_eq (k : ℕ) (n : Fin k → ℕ) (R : Type*) [CommRing R]
    (x : ProductsOfMatrixAlgebras k n R) :
    ⇑((ProductsOfMatrixAlgebras.basis k n R).repr x) = fun o =>
      x (finSigmaFinEquiv.symm o).1 (finProdFinEquiv.symm (finSigmaFinEquiv.symm o).2).1
        (finProdFinEquiv.symm (finSigmaFinEquiv.symm o).2).2 := by
  funext o
  rw [ProductsOfMatrixAlgebras.basis, Basis.repr_reindex_apply, Pi.basis_repr,
    ← MatrixAlgebras.basis_repr (n (finSigmaFinEquiv.symm o).1) R (x (finSigmaFinEquiv.symm o).1),
    Equiv.apply_symm_apply]

/-- The multiplication `(X_1, …, X_k)(Y_1, …, Y_k) := (X_1 Y_1, …, X_k Y_k)` of
`M_{n_1}(R) × ⋯ × M_{n_k}(R)`. -/
noncomputable def multiplicationInProductsOfMatrixAlgebras (k : ℕ) (n : Fin k → ℕ) (R : Type*)
    [CommRing R] :
    ProductsOfMatrixAlgebras k n R →ₗ[R] ProductsOfMatrixAlgebras k n R →ₗ[R]
      ProductsOfMatrixAlgebras k n R :=
  LinearMap.mul R (ProductsOfMatrixAlgebras k n R)

/-- Squaring `X ↦ XX = (X_1², …, X_k²)` in `M_{n_1}(R) × ⋯ × M_{n_k}(R)`: the coordinates of the
square in the basis of matrix units as polynomials in the coordinates of `X`. -/
noncomputable def squaringInProductsOfMatrixAlgebras (k : ℕ) (n : Fin k → ℕ) (R : Type*)
    [CommRing R] : Fin (∑ l, n l * n l) → MvPolynomial (Fin (∑ l, n l * n l)) R :=
  diagonalPolynomial (ProductsOfMatrixAlgebras.basis k n R) (ProductsOfMatrixAlgebras.basis k n R)
    (LinearMap.mul R (ProductsOfMatrixAlgebras k n R))

/-- The commutator `XY - YX = (X_1 Y_1 - Y_1 X_1, …, X_k Y_k - Y_k X_k)` in
`M_{n_1}(R) × ⋯ × M_{n_k}(R)`. -/
noncomputable def commutatorInProductsOfMatrixAlgebras (k : ℕ) (n : Fin k → ℕ) (R : Type*)
    [CommRing R] :
    ProductsOfMatrixAlgebras k n R →ₗ[R] ProductsOfMatrixAlgebras k n R →ₗ[R]
      ProductsOfMatrixAlgebras k n R :=
  LinearMap.mk₂ R (fun x y => x * y - y * x)
    (fun x x' y => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun x y y' => by simp only [add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])

/-- Simultaneous square matrix multiplication `(X, Y) ↦ (X_1 Y_1, …, X_p Y_p)` of `p` pairs of
`q × q` matrices over `R`, each tuple given by the entries of its matrices one after another, each
in row-major order: the bilinear map of the library's `Tensor.simMatMul R p q`. -/
def simultaneousMatrixMultiplication (R : Type*) [CommRing R] (p q : ℕ) :
    (Fin (p * (q * q)) → R) →ₗ[R] (Fin (p * (q * q)) → R) →ₗ[R] (Fin (p * (q * q)) → R) :=
  tensorBilin (Tensor.simMatMul R p q)

/-- Simultaneous multiplication of `p` pairs of square matrices of side `n^k` over `R`, the
simultaneous square matrix multiplication with side `q := n^k`, whose inputs have the record's
`p n^(2k)` coordinates. -/
def simultaneousMatrixMultiplicationPowerSide (R : Type*) [CommRing R] (p n k : ℕ) :
    (Fin (p * (n ^ k * n ^ k)) → R) →ₗ[R] (Fin (p * (n ^ k * n ^ k)) → R) →ₗ[R]
      (Fin (p * (n ^ k * n ^ k)) → R) :=
  simultaneousMatrixMultiplication R p (n ^ k)

/-- The sizes `(1, …, 1, 2, …, 2)` with `a` ones and `b` twos. -/
def scalarAndTwoByTwoSizes (a b : ℕ) : Fin (a + b) → ℕ :=
  fun l => if (l : ℕ) < a then 1 else 2

/-- The multiplication of `R^a × M_2(R)^b`, which sends `(x_1, …, x_a, X_1, …, X_b)` and
`(y_1, …, y_a, Y_1, …, Y_b)` to `(x_1 y_1, …, x_a y_a, X_1 Y_1, …, X_b Y_b)`, the product of
matrix algebras with the sizes `(1, …, 1, 2, …, 2)`. -/
noncomputable def multiplicationInProductsOfScalarAnd2x2MatrixAlgebras (a b : ℕ) (R : Type*)
    [CommRing R] :
    ProductsOfMatrixAlgebras (a + b) (scalarAndTwoByTwoSizes a b) R →ₗ[R]
      ProductsOfMatrixAlgebras (a + b) (scalarAndTwoByTwoSizes a b) R →ₗ[R]
        ProductsOfMatrixAlgebras (a + b) (scalarAndTwoByTwoSizes a b) R :=
  LinearMap.mul R (ProductsOfMatrixAlgebras (a + b) (scalarAndTwoByTwoSizes a b) R)

/-- The products of scalar and two by two matrix algebras have dimension `a + 4b`. -/
theorem sum_scalarAndTwoByTwoSizes (a b : ℕ) :
    ∑ l, scalarAndTwoByTwoSizes a b l * scalarAndTwoByTwoSizes a b l = a + 4 * b := by
  rw [Fin.sum_univ_add]
  simp [scalarAndTwoByTwoSizes]
  ring

end Catalogue
