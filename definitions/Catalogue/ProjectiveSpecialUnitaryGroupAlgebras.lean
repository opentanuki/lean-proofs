import Catalogue.ProjectiveSpecialUnitaryGroups
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000555 (Projective special unitary group algebras) and its maps M002060 (Group algebra
multiplication for the projective special unitary groups), M002061 (Group algebra squaring for the
projective special unitary groups), M002062 (Group algebra commutator for the projective special
unitary groups), M002063 (Group algebra involution for the projective special unitary groups),
M002064 (Group algebra conjugation action for the projective special unitary groups), M002065 (Group
commutator map for the projective special unitary groups).

The group algebra `R[²A_n(q²)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record
O000511, with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of
the group in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The
commutator, the involution, and the conjugation action are the maps `commutatorMap`, `invol`, and
`conjAction` of `OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[²A_n(q²)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `²A_n(q²)` and the product `e_g e_h := e_{gh}`. -/
abbrev ProjectiveSpecialUnitaryGroupAlgebras (n p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (ProjectiveSpecialUnitaryGroups n p f)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[²A_n(q²)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def ProjectiveSpecialUnitaryGroupAlgebras.basis (n p f : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] {N : ℕ}
    (e : ProjectiveSpecialUnitaryGroups n p f ≃ Fin N) : Basis (Fin N) R (ProjectiveSpecialUnitaryGroupAlgebras n p f R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[²A_n(q²)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def projectiveSpecialUnitaryGroupAlgebraMultiplication (n p f : ℕ) [Fact p.Prime] (R :
    Type*) [CommRing R] :
    ProjectiveSpecialUnitaryGroupAlgebras n p f R →ₗ[R] ProjectiveSpecialUnitaryGroupAlgebras n p f R →ₗ[R] ProjectiveSpecialUnitaryGroupAlgebras n p f R :=
  LinearMap.mul R (ProjectiveSpecialUnitaryGroupAlgebras n p f R)

/-- Squaring `x ↦ x^2` in `R[²A_n(q²)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def projectiveSpecialUnitaryGroupAlgebraSquaring (n p f : ℕ) [Fact p.Prime] (R :
    Type*) [CommRing R] {N : ℕ} (e : ProjectiveSpecialUnitaryGroups n p f ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (ProjectiveSpecialUnitaryGroupAlgebras.basis n p f R e) (ProjectiveSpecialUnitaryGroupAlgebras.basis n p f R e) (LinearMap.mul R (ProjectiveSpecialUnitaryGroupAlgebras n p f R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[²A_n(q²)]`. -/
noncomputable def projectiveSpecialUnitaryGroupAlgebraCommutator (n p f : ℕ) [Fact p.Prime] (R :
    Type*) [CommRing R] :
    ProjectiveSpecialUnitaryGroupAlgebras n p f R →ₗ[R] ProjectiveSpecialUnitaryGroupAlgebras n p f R →ₗ[R] ProjectiveSpecialUnitaryGroupAlgebras n p f R :=
  GroupTheory.commutatorMap

/-- The involution of `R[²A_n(q²)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def projectiveSpecialUnitaryGroupAlgebraInvolution (n p f : ℕ) [Fact p.Prime] (R :
    Type*) [CommRing R] :
    ProjectiveSpecialUnitaryGroupAlgebras n p f R →ₗ[R] ProjectiveSpecialUnitaryGroupAlgebras n p f R :=
  GroupTheory.invol

/-- The conjugation action of `R[²A_n(q²)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def projectiveSpecialUnitaryGroupAlgebraConjugationAction (n p f : ℕ) [Fact p.Prime]
    (R : Type*) [CommRing R] :
    ProjectiveSpecialUnitaryGroupAlgebras n p f R →ₗ[R] ProjectiveSpecialUnitaryGroupAlgebras n p f R →ₗ[R] ProjectiveSpecialUnitaryGroupAlgebras n p f R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[²A_n(q²)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def projectiveSpecialUnitaryGroupAlgebraGroupCommutator (n p f : ℕ) [Fact p.Prime] (R
    : Type*) [CommRing R] :
    ProjectiveSpecialUnitaryGroupAlgebras n p f R →ₗ[R] ProjectiveSpecialUnitaryGroupAlgebras n p f R →ₗ[R] ProjectiveSpecialUnitaryGroupAlgebras n p f R :=
  SimpleGroupAlgebras.groupCommutatorMap (ProjectiveSpecialUnitaryGroups n p f) R

end Catalogue
