import Catalogue.Support.Matrices

/-! The gram product of a zero-diagonal skew-symmetric matrix: M000216 (Gram product of a
zero-diagonal skew-symmetric matrix), a quadratic polynomial map whose outputs are the entries on
and above the diagonal of the symmetric matrix `KKᵀ` in row-major order. The record asks for
`n ≥ 2`; the definition also covers `n = 1`, where the matrix is zero. -/

namespace Catalogue

open MvPolynomial

/-- The Gram product `K ↦ KKᵀ` of a zero-diagonal skew-symmetric `n × n` matrix `K`, given by its
entries `κ_ij`, `i < j`, in row-major order, with `K_ji = -κ_ij`: the entries
`C_ij := ∑ k, K_ik K_jk`, `i ≤ j`, in row-major order, as polynomials in the coordinates of `K`. -/
noncomputable def gramProductOfAZeroDiagonalSkewSymmetricMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin (n * (n - 1) / 2)) R :=
  upperEntries n (skewOfCoords n X * (skewOfCoords n X).transpose)

end Catalogue
