import Catalogue.Support.Matrices

/-! The gram product of a diagonal-plus-skew matrix: M000217 (Gram product of a diagonal-plus-skew
matrix), a quadratic polynomial map whose outputs are the entries on and above the diagonal of the
symmetric matrix `WWᵀ` in row-major order. -/

namespace Catalogue

open MvPolynomial

/-- The Gram product `W ↦ WWᵀ` of a diagonal-plus-skew `n × n` matrix `W`, given by its entries
`w_ij`, `i ≤ j`, in row-major order, with `W_ji = -w_ij` for `i < j`: the entries
`C_ij := ∑ k, W_ik W_jk`, `i ≤ j`, in row-major order, as polynomials in the coordinates of `W`. -/
noncomputable def gramProductOfADiagonalPlusSkewMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin (n * (n + 1) / 2)) R :=
  upperEntries n (diagSkewOfCoords n X * (diagSkewOfCoords n X).transpose)

end Catalogue
