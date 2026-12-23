import Catalogue.Support.Matrices

/-! The gram product of a symmetric matrix: M000215 (Gram product of a symmetric matrix), a
quadratic polynomial map whose outputs are the entries on and above the diagonal of the symmetric
matrix `SSᵀ` in row-major order. -/

namespace Catalogue

open MvPolynomial

/-- The Gram product `S ↦ SSᵀ` of a symmetric `n × n` matrix `S`, given by its entries `s_ij`,
`i ≤ j`, in row-major order: the entries `C_ij := ∑ k, S_ik S_jk`, `i ≤ j`, in row-major order, as
polynomials in the coordinates of `S`. -/
noncomputable def gramProductOfASymmetricMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin (n * (n + 1) / 2)) R :=
  upperEntries n (symmetricOfCoords n X * (symmetricOfCoords n X).transpose)

end Catalogue
