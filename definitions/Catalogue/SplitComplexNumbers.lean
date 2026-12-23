import Catalogue.Support.Hypercomplex

/-! The split-complex numbers and their maps: O000306 (Split-complex numbers), M001025
(Split-complex multiplication), M001026 (Split-complex squaring), M001027 (Split-complex
conjugation), M001028 (Split-complex norm), and M001029 (Split-complex inverse).

The split-complex numbers over a commutative ring `R` are the quotient `R[j]/(j^2 - 1)` of the
polynomial ring, Mathlib's `AdjoinRoot`, with the basis `1, j`. Polynomial maps take as variables
the coordinates of their input, and the rational inverse is defined over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The split-complex numbers over a commutative ring `R`: the quotient `R[j]/(j^2 - 1)` of the
polynomial ring `R[j]`. -/
abbrev SplitComplexNumbers (R : Type*) [CommRing R] : Type _ :=
  AdjoinRoot (Polynomial.X ^ 2 - 1 : Polynomial R)

/-- The basis `1, j` of the split-complex numbers. -/
noncomputable def SplitComplexNumbers.basis (R : Type*) [CommRing R] :
    Basis (Fin 2) R (SplitComplexNumbers R) :=
  monicQuotientBasis (Polynomial.X ^ 2 - 1) 2 (by compute_degree!) (by simp [Polynomial.coeff_one])

/-- Split-complex multiplication, the bilinear map `(z, w) ↦ zw`, which is
`(a + bj)(c + dj) = (ac + bd) + (ad + bc)j`. -/
noncomputable def splitComplexMultiplication (R : Type*) [CommRing R] :
    SplitComplexNumbers R →ₗ[R] SplitComplexNumbers R →ₗ[R] SplitComplexNumbers R :=
  LinearMap.mul R (SplitComplexNumbers R)

/-- Split-complex squaring `z ↦ z^2 := zz`: the coordinates of `z^2` in the basis `1, j` as
polynomials in the coordinates of `z`. -/
noncomputable def splitComplexSquaring (R : Type*) [CommRing R] :
    Fin 2 → MvPolynomial (Fin 2) R :=
  diagonalPolynomial (SplitComplexNumbers.basis R) (SplitComplexNumbers.basis R)
    (LinearMap.mul R (SplitComplexNumbers R))

/-- Split-complex conjugation `a + bj ↦ a - bj`, the linear map that fixes `1` and negates `j`. -/
noncomputable def splitComplexConjugation (R : Type*) [CommRing R] :
    SplitComplexNumbers R →ₗ[R] SplitComplexNumbers R :=
  Hypercomplex.diagonalMap (SplitComplexNumbers.basis R) ![1, -1]

/-- The split-complex norm `N(z) := z z̄ = a^2 - b^2` of `z = a + bj`. -/
noncomputable def splitComplexNorm (R : Type*) [CommRing R] : Fin 1 → MvPolynomial (Fin 2) R :=
  fun _ => X 0 ^ 2 - X 1 ^ 2

/-- The split-complex inverse `z⁻¹ := N(z)⁻¹ z̄ = (a - bj) / (a^2 - b^2)`, as rational functions
of the coordinates `a, b` of `z` over a field `F`. -/
noncomputable def splitComplexInverse (F : Type*) [Field F] :
    Fin 2 → StraightLine.Division.RatFun 2 F :=
  let x := StraightLine.Division.vars 2 F
  let N := x 0 ^ 2 - x 1 ^ 2
  ![x 0 / N, -x 1 / N]

end Catalogue
