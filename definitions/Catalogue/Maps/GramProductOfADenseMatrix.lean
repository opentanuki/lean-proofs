import Catalogue.Support.Matrices

/-! The gram product of a dense matrix: M000213 (Gram product of a dense matrix), a quadratic
polynomial map whose outputs are the entries on and above the diagonal of the symmetric matrix `AAᵀ`
in row-major order. -/

namespace Catalogue

open MvPolynomial

/-- The Gram product `A ↦ AAᵀ` of a dense `n × p` matrix `A`, given by its entries in row-major
order: the entries `C_ij := ∑ k, A_ik A_jk`, `i ≤ j`, in row-major order, as polynomials in the
coordinates of `A`. -/
noncomputable def gramProductOfADenseMatrix (R : Type*) [CommRing R] (n p : ℕ) :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin (n * p)) R :=
  upperEntries n (denseOfCoords n p X * (denseOfCoords n p X).transpose)

end Catalogue
