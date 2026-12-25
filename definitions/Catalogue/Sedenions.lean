import Catalogue.CayleyDicksonAlgebras

/-! The sedenions and their maps: O000011 (Sedenions), M000018 (Sedenion multiplication), M000622
(Sedenion squaring), M000623 (Sedenion commutator), M000624 (Sedenion associator), M000625 (Sedenion
conjugation), M000626 (Sedenion norm), M000627 (Sedenion inverse), and M003706 (Cross product of
pure sedenions).

The sedenions over a commutative ring `R` are the Cayley-Dickson algebra `A_4` of
`Catalogue.CayleyDicksonAlgebras`, with the basis `e_0, …, e_15` and
`e_i e_j = s_4(i, j) e_{i ⊕ j}`, and their maps are those of `A_4`. Over the integers they are not
associative, so they have no `Ring` instance; `e_0` is the identity. The squaring and norm maps are
polynomials in the coordinates of their input, and the inverse is a rational map over a field. A
pure sedenion `u_1 e_1 + ⋯ + u_15 e_15` is given by its coordinates `u : Fin 15 → R`, and the cross
product of two pure sedenions is the imaginary part of their product. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The sedenions over a commutative ring `R`, the Cayley-Dickson algebra `A_4` obtained from `R` by four doublings `(a, b)(c, d) := (ac - d̄b, da + bc̄)`. -/
abbrev Sedenions (R : Type*) [CommRing R] : Type _ :=
  CayleyDicksonAlgebras 4 R

/-- The basis `e_0, …, e_15` of the sedenions, in which `e_i e_j = s_4(i, j) e_{i ⊕ j}`. -/
noncomputable def Sedenions.basis (R : Type*) [CommRing R] : Basis (Fin 16) R (Sedenions R) :=
  CayleyDicksonAlgebras.basis 4 R

/-- Sedenion multiplication, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def sedenionMultiplication (R : Type*) [CommRing R] :
    Sedenions R →ₗ[R] Sedenions R →ₗ[R] Sedenions R :=
  cayleyDicksonMultiplication 4 R

/-- Sedenion squaring `x ↦ xx`: the coordinates of `xx` in the basis `e_0, …, e_15` as
polynomials in the coordinates of `x`. -/
noncomputable def sedenionSquaring (R : Type*) [CommRing R] : Fin 16 → MvPolynomial (Fin 16) R :=
  cayleyDicksonSquaring 4 R

/-- The sedenion commutator, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def sedenionCommutator (R : Type*) [CommRing R] :
    Sedenions R →ₗ[R] Sedenions R →ₗ[R] Sedenions R :=
  cayleyDicksonCommutator 4 R

/-- The sedenion associator, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def sedenionAssociator (R : Type*) [CommRing R] :
    Sedenions R →ₗ[R] Sedenions R →ₗ[R] Sedenions R →ₗ[R] Sedenions R :=
  cayleyDicksonAssociator 4 R

/-- Sedenion conjugation `x ↦ x̄ := x_0 e_0 - ∑_{i ≥ 1} x_i e_i`, which negates the 15
imaginary coordinates. -/
noncomputable def sedenionConjugation (R : Type*) [CommRing R] : Sedenions R →ₗ[R] Sedenions R :=
  cayleyDicksonConjugation 4 R

/-- The sedenion norm `N(x) := x x̄ = ∑ i, x_i^2`, as a polynomial in the coordinates of `x`. -/
noncomputable def sedenionNorm (R : Type*) [CommRing R] : Fin 1 → MvPolynomial (Fin 16) R :=
  cayleyDicksonNorm 4 R

/-- The sedenion inverse `x⁻¹ := N(x)⁻¹ x̄` with `N(x) := ∑ i, x_i^2`, as rational functions of
the coordinates of `x` over a field `F`. -/
noncomputable def sedenionInverse (F : Type*) [Field F] :
    Fin 16 → StraightLine.Division.RatFun 16 F :=
  cayleyDicksonInverse 4 F

/-- The cross product of pure sedenions `u × v := Im(uv)` on their coordinates in `e_1, …, e_15`. -/
noncomputable def pureSedenionCrossProduct (R : Type*) [CommRing R] :
    (Fin 15 → R) →ₗ[R] (Fin 15 → R) →ₗ[R] (Fin 15 → R) :=
  cayleyDicksonCrossProduct 4 R

end Catalogue
