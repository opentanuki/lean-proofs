import Catalogue.JordanAlgebrasFullMatrices
import Catalogue.JordanAlgebrasUpperTriangularMatrices

/-! Lean definitions of the determinants of the special Jordan algebras of matrices: M003703 (of the
special Jordan algebras `M_n(F)^+` of full matrix algebras, O000229) and M003704 (of the Jordan
algebras `T_n(F)^+` of upper triangular matrices, O000233). Each is the determinant of the
underlying matrix, a polynomial in the coordinates of the element in the basis of matrix units. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- Full matrix Jordan algebra determinant (M003703): the determinant of the underlying matrix of an
element of `M_n(F)^+` (O000229), whose entry `(i, j)` is the coordinate of index
`finProdFinEquiv (i, j)`, as a polynomial of degree `n` in the `n²` coordinates. -/
noncomputable def matrixJordanDeterminant (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin 1 → MvPolynomial (Fin (n * n)) F :=
  fun _ => (Matrix.of fun i j => X (finProdFinEquiv (i, j))).det

/-- Upper triangular matrix Jordan algebra determinant (M003704): the determinant of the underlying
upper triangular matrix of an element of `T_n(F)^+` (O000233), whose entry at the `a`-th position
of `JordanAlgebrasUpperTriangularMatrices.positions n` is the coordinate of index `a`, the product
of the `n` diagonal coordinates. -/
noncomputable def triangularJordanDeterminant (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin 1 → MvPolynomial (Fin (n * (n + 1) / 2)) F :=
  fun _ => (Matrix.of fun i j : Fin n => ∑ a : Fin (n * (n + 1) / 2),
    if (JordanAlgebrasUpperTriangularMatrices.positions n).getD a (0, 0) = ((i : ℕ), (j : ℕ))
    then X a else 0).det

end Catalogue
