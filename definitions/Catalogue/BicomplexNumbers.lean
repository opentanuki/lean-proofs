import Catalogue.MulticomplexNumbers

/-! The bicomplex numbers and their maps: O000307 (Bicomplex numbers), M001030 (Bicomplex
multiplication), M001031 (Bicomplex squaring), M001032 (Bicomplex conjugation of type 1), M001033
(Bicomplex conjugation of type 2), M001034 (Bicomplex conjugation of type 3), M001035 (Bicomplex
norm), and M001036 (Bicomplex inverse).

The bicomplex numbers `R[i₁, i₂]/(i₁^2 + 1, i₂^2 + 1)` over a commutative ring `R` are the
multicomplex numbers `ℂ_2(R)` of `Catalogue.MulticomplexNumbers`, a commutative `R`-algebra, with
the basis `1, i₁, i₂, j` for `j := i₁i₂`. An element `Z = x₀ + x₁i₁ + x₂i₂ + x₃j` is
`z₁ + z₂i₂` with the complex numbers `z₁ := x₀ + x₁i₁` and `z₂ := x₂ + x₃i₁` of
`R[i₁]/(i₁^2 + 1)`. The norm takes values in these complex numbers, with coordinates in the basis
`1, i₁`, and the inverse is a rational map over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The bicomplex numbers `R[i₁, i₂]/(i₁^2 + 1, i₂^2 + 1)` over a commutative ring `R`, in which
`i₁^2 = i₂^2 = -1`, `j^2 = 1`, `i₁i₂ = j`, `i₁j = -i₂`, `i₂j = -i₁`, and all products commute. -/
abbrev BicomplexNumbers (R : Type*) [CommRing R] : Type _ :=
  MulticomplexNumbers 2 R

/-- The basis `1, i₁, i₂, j` of the bicomplex numbers, with `j := i₁i₂`. -/
noncomputable def BicomplexNumbers.basis (R : Type*) [CommRing R] :
    Basis (Fin 4) R (BicomplexNumbers R) :=
  MulticomplexNumbers.basis 2 R

/-- Bicomplex multiplication, the bilinear map `(Z, W) ↦ ZW`, which is
`(z₁ + z₂i₂)(w₁ + w₂i₂) = (z₁w₁ - z₂w₂) + (z₁w₂ + z₂w₁)i₂`. -/
noncomputable def bicomplexMultiplication (R : Type*) [CommRing R] :
    BicomplexNumbers R →ₗ[R] BicomplexNumbers R →ₗ[R] BicomplexNumbers R :=
  LinearMap.mul R (BicomplexNumbers R)

/-- Bicomplex squaring `Z ↦ Z^2 := ZZ = (z₁^2 - z₂^2) + 2z₁z₂i₂`: the coordinates of `Z^2` in the
basis `1, i₁, i₂, j` as polynomials in the coordinates of `Z`. -/
noncomputable def bicomplexSquaring (R : Type*) [CommRing R] : Fin 4 → MvPolynomial (Fin 4) R :=
  diagonalPolynomial (BicomplexNumbers.basis R) (BicomplexNumbers.basis R)
    (LinearMap.mul R (BicomplexNumbers R))

/-- The bicomplex conjugation of type 1, `Z^†₁ := z̄₁ + z̄₂i₂ = x₀ - x₁i₁ + x₂i₂ - x₃j`, which
conjugates both complex coordinates and negates `i₁` and `j`. -/
noncomputable def bicomplexConjugationType1 (R : Type*) [CommRing R] :
    BicomplexNumbers R →ₗ[R] BicomplexNumbers R :=
  Hypercomplex.diagonalMap (BicomplexNumbers.basis R) ![1, -1, 1, -1]

/-- The bicomplex conjugation of type 2, `Z^†₂ := z₁ - z₂i₂ = x₀ + x₁i₁ - x₂i₂ - x₃j`, which
negates `i₂` and `j`. -/
noncomputable def bicomplexConjugationType2 (R : Type*) [CommRing R] :
    BicomplexNumbers R →ₗ[R] BicomplexNumbers R :=
  Hypercomplex.diagonalMap (BicomplexNumbers.basis R) ![1, 1, -1, -1]

/-- The bicomplex conjugation of type 3, `Z^†₃ := z̄₁ - z̄₂i₂ = x₀ - x₁i₁ - x₂i₂ + x₃j`, the
composite of the other two, which negates `i₁` and `i₂`. -/
noncomputable def bicomplexConjugationType3 (R : Type*) [CommRing R] :
    BicomplexNumbers R →ₗ[R] BicomplexNumbers R :=
  Hypercomplex.diagonalMap (BicomplexNumbers.basis R) ![1, -1, -1, 1]

/-- The bicomplex norm `N(Z) := Z Z^†₂ = z₁^2 + z₂^2 = (x₀^2 - x₁^2 + x₂^2 - x₃^2) + 2(x₀x₁ + x₂x₃)i₁`,
a complex number: its coordinates in the basis `1, i₁` as polynomials in the coordinates of
`Z`. -/
noncomputable def bicomplexNorm (R : Type*) [CommRing R] : Fin 2 → MvPolynomial (Fin 4) R :=
  ![X 0 ^ 2 - X 1 ^ 2 + X 2 ^ 2 - X 3 ^ 2, 2 * (X 0 * X 1 + X 2 * X 3)]

/-- The bicomplex inverse `Z⁻¹ := N(Z)⁻¹ Z^†₂ = (u - vi₁)(z₁ - z₂i₂) / (u^2 + v^2)`, where
`u + vi₁ := N(Z) = z₁^2 + z₂^2`, as rational functions of the coordinates of `Z` over a field
`F`. -/
noncomputable def bicomplexInverse (F : Type*) [Field F] :
    Fin 4 → StraightLine.Division.RatFun 4 F :=
  let x := StraightLine.Division.vars 4 F
  let u := x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2
  let v := 2 * (x 0 * x 1 + x 2 * x 3)
  let D := u ^ 2 + v ^ 2
  ![(u * x 0 + v * x 1) / D, (u * x 1 - v * x 0) / D, -(u * x 2 + v * x 3) / D,
    -(u * x 3 - v * x 2) / D]

end Catalogue
