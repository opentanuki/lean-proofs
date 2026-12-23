import Catalogue.Support.Hypercomplex

/-! The dual numbers and their maps: O000305 (Dual numbers), M001020 (Dual number
multiplication), M001021 (Dual number squaring), M001022 (Dual number conjugation), M001023 (Dual
number norm), and M001024 (Dual number inverse).

The dual numbers over a commutative ring `R` are the quotient `R[ε]/(ε^2)` of the polynomial ring,
Mathlib's `AdjoinRoot`, with the basis `1, ε`. Polynomial maps take as variables the coordinates
of their input, and the rational inverse is defined over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The dual numbers over a commutative ring `R`: the quotient `R[ε]/(ε^2)` of the polynomial ring
`R[ε]`. -/
abbrev DualNumbers (R : Type*) [CommRing R] : Type _ :=
  AdjoinRoot (Polynomial.X ^ 2 : Polynomial R)

/-- The basis `1, ε` of the dual numbers. -/
noncomputable def DualNumbers.basis (R : Type*) [CommRing R] : Basis (Fin 2) R (DualNumbers R) :=
  monicQuotientBasis (Polynomial.X ^ 2) 2 (by compute_degree!) (by simp)

/-- Dual number multiplication, the bilinear map `(z, w) ↦ zw`, which is
`(a + bε)(c + dε) = ac + (ad + bc)ε`. -/
noncomputable def dualNumberMultiplication (R : Type*) [CommRing R] :
    DualNumbers R →ₗ[R] DualNumbers R →ₗ[R] DualNumbers R :=
  LinearMap.mul R (DualNumbers R)

/-- Dual number squaring `z ↦ z^2 := zz`: the coordinates of `z^2` in the basis `1, ε` as
polynomials in the coordinates of `z`. -/
noncomputable def dualNumberSquaring (R : Type*) [CommRing R] : Fin 2 → MvPolynomial (Fin 2) R :=
  diagonalPolynomial (DualNumbers.basis R) (DualNumbers.basis R) (LinearMap.mul R (DualNumbers R))

/-- Dual number conjugation `a + bε ↦ a - bε`, the linear map that fixes `1` and negates `ε`. -/
noncomputable def dualNumberConjugation (R : Type*) [CommRing R] :
    DualNumbers R →ₗ[R] DualNumbers R :=
  Hypercomplex.diagonalMap (DualNumbers.basis R) ![1, -1]

/-- The dual number norm `N(z) := z z̄ = a^2` of `z = a + bε`. -/
noncomputable def dualNumberNorm (R : Type*) [CommRing R] : Fin 1 → MvPolynomial (Fin 2) R :=
  fun _ => X 0 ^ 2

/-- The dual number inverse `z⁻¹ := N(z)⁻¹ z̄ = (a - bε) / a^2`, which is `a⁻¹ - a⁻² b ε`, as
rational functions of the coordinates `a, b` of `z` over a field `F`. -/
noncomputable def dualNumberInverse (F : Type*) [Field F] :
    Fin 2 → StraightLine.Division.RatFun 2 F :=
  let x := StraightLine.Division.vars 2 F
  ![x 0 / x 0 ^ 2, -x 1 / x 0 ^ 2]

end Catalogue
