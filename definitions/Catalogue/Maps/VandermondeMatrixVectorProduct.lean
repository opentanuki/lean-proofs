import Catalogue.MatrixAlgebras

/-! The Vandermonde matrix-vector product: M000110 (Vandermonde matrix-vector product), a polynomial
map whose variables are the nodes `x_1, …, x_n` followed by the entries of `v`. -/

namespace Catalogue

open MvPolynomial

/-- The product `w := V(x) v` of the Vandermonde matrix `V(x) = (x_i^(j-1))` of the nodes
`x_1, …, x_n` and a vector `v ∈ R^n`: `w_i := ∑ j, x_i^(j-1) v_j`, as polynomials in the variables
`X 0, …, X (n-1)` for the nodes and `X n, …, X (2n-1)` for `v`. -/
noncomputable def vandermondeMatrixVectorProduct (R : Type*) [CommRing R] (n : ℕ) :
    Fin n → MvPolynomial (Fin (n + n)) R :=
  fun i => ∑ j : Fin n, X (Fin.castAdd n i) ^ (j : ℕ) * X (Fin.natAdd n j)

end Catalogue
