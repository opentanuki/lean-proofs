import OpenTanuki.RepresentationTheory.Wigner

/-! Lean definition of the record M003408 (Wigner D-matrix of SU(2) in quaternion coordinates). -/

namespace Catalogue

open OpenTanuki OpenTanuki.RepresentationTheory MvPolynomial

/-- The Wigner D-matrix of spin `n/2` in quaternion coordinates, with its entries in row-major
order as polynomials in the coordinates `a, b, c, d` of `q = a + bi + cj + dk`: entry `(s, t)` is
the coefficient of `x^s y^(n-s)` in the image of `x^t y^(n-t)` under the substitution by the
complex matrix `[[a + ib, -(c + id)], [c - id, a - ib]]`, for an element `i` of `K`. -/
noncomputable def su2WignerDMatrix (K : Type*) [CommRing K] (i : K) (n : ℕ) :
    Fin ((n + 1) * (n + 1)) → MvPolynomial (Fin 4) K :=
  vecOfMatrix (wignerSU2Quat i n)

end Catalogue
