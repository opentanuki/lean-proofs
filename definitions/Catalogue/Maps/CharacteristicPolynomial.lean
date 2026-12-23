import Catalogue.MatrixAlgebras
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! The characteristic polynomial: M001104 (Characteristic polynomial), whose coefficients are
polynomials in the entries of the matrix, defined through Mathlib's `Matrix.charpoly`, the
determinant of `tI - X` over `R[t]`. -/

namespace Catalogue

open MvPolynomial

/-- The coefficients `c_0, c_1, …, c_(n-1)` of the characteristic polynomial
`det(tI - X) = t^n + c_(n-1) t^(n-1) + ⋯ + c_1 t + c_0` of an `n × n` matrix `X` over `R`, in this
order, as polynomials in the entries of `X` in row-major order. -/
noncomputable def characteristicPolynomial (n : ℕ) (R : Type*) [CommRing R] :
    Fin n → MvPolynomial (Fin (n * n)) R :=
  fun k => (Matrix.of fun i j => X (finProdFinEquiv (i, j)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) R)).charpoly.coeff k

end Catalogue
