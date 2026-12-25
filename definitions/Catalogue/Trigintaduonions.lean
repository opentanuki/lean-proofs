import Catalogue.CayleyDicksonAlgebras

/-! The trigintaduonions and their maps: O000012 (Trigintaduonions), M000019 (Trigintaduonion
multiplication), M000628 (Trigintaduonion squaring), M000629 (Trigintaduonion commutator), M000630
(Trigintaduonion associator), M000631 (Trigintaduonion conjugation), M000632 (Trigintaduonion norm),
M000633 (Trigintaduonion inverse), and M003707 (Cross product of pure trigintaduonions).

The trigintaduonions over a commutative ring `R` are the Cayley-Dickson algebra `A_5` of
`Catalogue.CayleyDicksonAlgebras`, with the basis `e_0, …, e_31` and
`e_i e_j = s_5(i, j) e_{i ⊕ j}`, and their maps are those of `A_5`. Over the integers they are not
associative, so they have no `Ring` instance; `e_0` is the identity. The squaring and norm maps are
polynomials in the coordinates of their input, and the inverse is a rational map over a field. A
pure trigintaduonion `u_1 e_1 + ⋯ + u_31 e_31` is given by its coordinates `u : Fin 31 → R`, and
the cross product of two pure trigintaduonions is the imaginary part of their product. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The trigintaduonions over a commutative ring `R`, the Cayley-Dickson algebra `A_5` obtained from `R` by five doublings `(a, b)(c, d) := (ac - d̄b, da + bc̄)`. -/
abbrev Trigintaduonions (R : Type*) [CommRing R] : Type _ :=
  CayleyDicksonAlgebras 5 R

/-- The basis `e_0, …, e_31` of the trigintaduonions, in which `e_i e_j = s_5(i, j) e_{i ⊕ j}`. -/
noncomputable def Trigintaduonions.basis (R : Type*) [CommRing R] : Basis (Fin 32) R (Trigintaduonions R) :=
  CayleyDicksonAlgebras.basis 5 R

/-- Trigintaduonion multiplication, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def trigintaduonionMultiplication (R : Type*) [CommRing R] :
    Trigintaduonions R →ₗ[R] Trigintaduonions R →ₗ[R] Trigintaduonions R :=
  cayleyDicksonMultiplication 5 R

/-- Trigintaduonion squaring `x ↦ xx`: the coordinates of `xx` in the basis `e_0, …, e_31` as
polynomials in the coordinates of `x`. -/
noncomputable def trigintaduonionSquaring (R : Type*) [CommRing R] : Fin 32 → MvPolynomial (Fin 32) R :=
  cayleyDicksonSquaring 5 R

/-- The trigintaduonion commutator, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def trigintaduonionCommutator (R : Type*) [CommRing R] :
    Trigintaduonions R →ₗ[R] Trigintaduonions R →ₗ[R] Trigintaduonions R :=
  cayleyDicksonCommutator 5 R

/-- The trigintaduonion associator, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def trigintaduonionAssociator (R : Type*) [CommRing R] :
    Trigintaduonions R →ₗ[R] Trigintaduonions R →ₗ[R] Trigintaduonions R →ₗ[R] Trigintaduonions R :=
  cayleyDicksonAssociator 5 R

/-- Trigintaduonion conjugation `x ↦ x̄ := x_0 e_0 - ∑_{i ≥ 1} x_i e_i`, which negates the 31
imaginary coordinates. -/
noncomputable def trigintaduonionConjugation (R : Type*) [CommRing R] : Trigintaduonions R →ₗ[R] Trigintaduonions R :=
  cayleyDicksonConjugation 5 R

/-- The trigintaduonion norm `N(x) := x x̄ = ∑ i, x_i^2`, as a polynomial in the coordinates of `x`. -/
noncomputable def trigintaduonionNorm (R : Type*) [CommRing R] : Fin 1 → MvPolynomial (Fin 32) R :=
  cayleyDicksonNorm 5 R

/-- The trigintaduonion inverse `x⁻¹ := N(x)⁻¹ x̄` with `N(x) := ∑ i, x_i^2`, as rational functions of
the coordinates of `x` over a field `F`. -/
noncomputable def trigintaduonionInverse (F : Type*) [Field F] :
    Fin 32 → StraightLine.Division.RatFun 32 F :=
  cayleyDicksonInverse 5 F

/-- The cross product of pure trigintaduonions `u × v := Im(uv)` on their coordinates in
`e_1, …, e_31`. -/
noncomputable def pureTrigintaduonionCrossProduct (R : Type*) [CommRing R] :
    (Fin 31 → R) →ₗ[R] (Fin 31 → R) →ₗ[R] (Fin 31 → R) :=
  cayleyDicksonCrossProduct 5 R

end Catalogue
