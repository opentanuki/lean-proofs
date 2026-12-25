import Catalogue.CayleyDicksonAlgebras

/-! The octonions and their maps: O000010 (Octonions), M000017 (Octonion multiplication), M000616
(Octonion squaring), M000617 (Octonion commutator), M000618 (Octonion associator), M000619 (Octonion
conjugation), M000620 (Octonion norm), M000621 (Octonion inverse), and M003705 (Cross product of
pure octonions).

The octonions over a commutative ring `R` are the Cayley-Dickson algebra `A_3` of
`Catalogue.CayleyDicksonAlgebras`, with the basis `e_0, …, e_7` and `e_i e_j = s_3(i, j) e_{i ⊕ j}`,
and their maps are those of `A_3`. Over the integers they are not associative, so they have no
`Ring` instance; `e_0` is the identity. The squaring and norm maps are polynomials in the
coordinates of their input, and the inverse is a rational map over a field. A pure octonion
`u_1 e_1 + ⋯ + u_7 e_7` is given by its coordinates `u : Fin 7 → R`, and the cross product of two
pure octonions is the imaginary part of their product. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The octonions over a commutative ring `R`, the Cayley-Dickson algebra `A_3` obtained from `R` by three doublings `(a, b)(c, d) := (ac - d̄b, da + bc̄)`. -/
abbrev Octonions (R : Type*) [CommRing R] : Type _ :=
  CayleyDicksonAlgebras 3 R

/-- The basis `e_0, …, e_7` of the octonions, in which `e_i e_j = s_3(i, j) e_{i ⊕ j}`. -/
noncomputable def Octonions.basis (R : Type*) [CommRing R] : Basis (Fin 8) R (Octonions R) :=
  CayleyDicksonAlgebras.basis 3 R

/-- Octonion multiplication, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def octonionMultiplication (R : Type*) [CommRing R] :
    Octonions R →ₗ[R] Octonions R →ₗ[R] Octonions R :=
  cayleyDicksonMultiplication 3 R

/-- Octonion squaring `x ↦ xx`: the coordinates of `xx` in the basis `e_0, …, e_7` as
polynomials in the coordinates of `x`. -/
noncomputable def octonionSquaring (R : Type*) [CommRing R] : Fin 8 → MvPolynomial (Fin 8) R :=
  cayleyDicksonSquaring 3 R

/-- The octonion commutator, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def octonionCommutator (R : Type*) [CommRing R] :
    Octonions R →ₗ[R] Octonions R →ₗ[R] Octonions R :=
  cayleyDicksonCommutator 3 R

/-- The octonion associator, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def octonionAssociator (R : Type*) [CommRing R] :
    Octonions R →ₗ[R] Octonions R →ₗ[R] Octonions R →ₗ[R] Octonions R :=
  cayleyDicksonAssociator 3 R

/-- Octonion conjugation `x ↦ x̄ := x_0 e_0 - ∑_{i ≥ 1} x_i e_i`, which negates the 7
imaginary coordinates. -/
noncomputable def octonionConjugation (R : Type*) [CommRing R] : Octonions R →ₗ[R] Octonions R :=
  cayleyDicksonConjugation 3 R

/-- The octonion norm `N(x) := x x̄ = ∑ i, x_i^2`, as a polynomial in the coordinates of `x`. -/
noncomputable def octonionNorm (R : Type*) [CommRing R] : Fin 1 → MvPolynomial (Fin 8) R :=
  cayleyDicksonNorm 3 R

/-- The octonion inverse `x⁻¹ := N(x)⁻¹ x̄` with `N(x) := ∑ i, x_i^2`, as rational functions of
the coordinates of `x` over a field `F`. -/
noncomputable def octonionInverse (F : Type*) [Field F] :
    Fin 8 → StraightLine.Division.RatFun 8 F :=
  cayleyDicksonInverse 3 F

/-- The cross product of pure octonions `u × v := Im(uv)` on their coordinates in `e_1, …, e_7`. -/
noncomputable def pureOctonionCrossProduct (R : Type*) [CommRing R] :
    (Fin 7 → R) →ₗ[R] (Fin 7 → R) →ₗ[R] (Fin 7 → R) :=
  cayleyDicksonCrossProduct 3 R

end Catalogue
