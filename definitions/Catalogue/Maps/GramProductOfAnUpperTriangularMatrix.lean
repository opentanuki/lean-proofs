import Catalogue.Support.Matrices

/-! The gram product of an upper triangular matrix: M000214 (Gram product of an upper triangular
matrix), a quadratic polynomial map whose outputs are the entries on and above the diagonal of the
symmetric matrix `UUᵀ` in row-major order. -/

namespace Catalogue

open MvPolynomial

/-- The Gram product `U ↦ UUᵀ` of an upper triangular `n × n` matrix `U`, given by its entries
`u_ij`, `i ≤ j`, in row-major order: the entries `C_ij := ∑ k, U_ik U_jk`, `i ≤ j`, in row-major
order, as polynomials in the coordinates of `U`. -/
noncomputable def gramProductOfAnUpperTriangularMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin (n * (n + 1) / 2)) R :=
  upperEntries n (upperOfCoords n X * (upperOfCoords n X).transpose)

end Catalogue
