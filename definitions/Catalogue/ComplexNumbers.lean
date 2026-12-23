import Catalogue.Basic

/-! The complex numbers over a commutative ring and their maps: O000304 (Complex numbers),
M001015 (Complex multiplication), M001016 (Complex squaring), M001017 (Complex conjugation),
M001018 (Complex norm), and M001019 (Complex inverse).

The complex numbers over `R` are the quotient `R[i]/(i^2 + 1)`, Mathlib's `AdjoinRoot`, with the
basis `1, i`. Polynomial maps take as variables the coordinates of their input, and the
rational inverse is defined over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The complex numbers over a commutative ring `R`: the quotient `R[i]/(i^2 + 1)` of the
polynomial ring `R[i]`. -/
abbrev ComplexNumbers (R : Type*) [CommRing R] : Type _ :=
  AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R)

/-- The basis `1, i` of the complex numbers. -/
noncomputable def ComplexNumbers.basis (R : Type*) [CommRing R] :
    Basis (Fin 2) R (ComplexNumbers R) :=
  monicQuotientBasis (Polynomial.X ^ 2 + 1) 2 (by compute_degree!) (by simp [Polynomial.coeff_one])

/-- Complex multiplication, the bilinear map `(z, w) ↦ zw`. -/
noncomputable def complexMultiplication (R : Type*) [CommRing R] :
    ComplexNumbers R →ₗ[R] ComplexNumbers R →ₗ[R] ComplexNumbers R :=
  LinearMap.mul R (ComplexNumbers R)

/-- Complex squaring `z ↦ z^2 := zz`: the coordinates of `z^2` in the basis `1, i` as
polynomials in the coordinates of `z`. -/
noncomputable def complexSquaring (R : Type*) [CommRing R] : Fin 2 → MvPolynomial (Fin 2) R :=
  diagonalPolynomial (ComplexNumbers.basis R) (ComplexNumbers.basis R)
    (LinearMap.mul R (ComplexNumbers R))

/-- Complex conjugation `a + bi ↦ a - bi`, the linear map that fixes `1` and sends `i` to `-i`. -/
noncomputable def complexConjugation (R : Type*) [CommRing R] :
    ComplexNumbers R →ₗ[R] ComplexNumbers R :=
  (ComplexNumbers.basis R).constr R ![ComplexNumbers.basis R 0, -ComplexNumbers.basis R 1]

/-- The complex norm `N(z) := z z̄ = a^2 + b^2` of `z = a + bi`. -/
noncomputable def complexNorm (R : Type*) [CommRing R] : Fin 1 → MvPolynomial (Fin 2) R :=
  fun _ => X 0 ^ 2 + X 1 ^ 2

/-- The complex inverse `z⁻¹ := N(z)⁻¹ z̄ = (a - bi) / (a^2 + b^2)`, as rational functions of the
coordinates `a, b` of `z` over a field `F`. -/
noncomputable def complexInverse (F : Type*) [Field F] :
    Fin 2 → StraightLine.Division.RatFun 2 F :=
  let x := StraightLine.Division.vars 2 F
  let N := x 0 ^ 2 + x 1 ^ 2
  ![x 0 / N, -x 1 / N]

end Catalogue
