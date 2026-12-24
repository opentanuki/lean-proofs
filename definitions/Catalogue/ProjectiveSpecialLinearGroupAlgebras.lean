import Catalogue.ProjectiveSpecialLinearGroups
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000546 (Projective special linear group algebras) and its maps M002006 (Group algebra
multiplication for the projective special linear groups), M002007 (Group algebra squaring for the
projective special linear groups), M002008 (Group algebra commutator for the projective special
linear groups), M002009 (Group algebra involution for the projective special linear groups), M002010
(Group algebra conjugation action for the projective special linear groups), M002011 (Group
commutator map for the projective special linear groups).

The group algebra `R[A_n(q)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record O000502,
with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group
in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the
involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of
`OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[A_n(q)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `A_n(q)` and the product `e_g e_h := e_{gh}`. -/
abbrev ProjectiveSpecialLinearGroupAlgebras (n : ℕ) (K : Type*) [Field K] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (ProjectiveSpecialLinearGroups n K)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[A_n(q)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def ProjectiveSpecialLinearGroupAlgebras.basis (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] {N : ℕ}
    (e : ProjectiveSpecialLinearGroups n K ≃ Fin N) : Basis (Fin N) R (ProjectiveSpecialLinearGroupAlgebras n K R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[A_n(q)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def projectiveSpecialLinearGroupAlgebraMultiplication (n : ℕ) (K : Type*) [Field K] (R
    : Type*) [CommRing R] :
    ProjectiveSpecialLinearGroupAlgebras n K R →ₗ[R] ProjectiveSpecialLinearGroupAlgebras n K R →ₗ[R] ProjectiveSpecialLinearGroupAlgebras n K R :=
  LinearMap.mul R (ProjectiveSpecialLinearGroupAlgebras n K R)

/-- Squaring `x ↦ x^2` in `R[A_n(q)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def projectiveSpecialLinearGroupAlgebraSquaring (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] {N : ℕ} (e : ProjectiveSpecialLinearGroups n K ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (ProjectiveSpecialLinearGroupAlgebras.basis n K R e) (ProjectiveSpecialLinearGroupAlgebras.basis n K R e) (LinearMap.mul R (ProjectiveSpecialLinearGroupAlgebras n K R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[A_n(q)]`. -/
noncomputable def projectiveSpecialLinearGroupAlgebraCommutator (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] :
    ProjectiveSpecialLinearGroupAlgebras n K R →ₗ[R] ProjectiveSpecialLinearGroupAlgebras n K R →ₗ[R] ProjectiveSpecialLinearGroupAlgebras n K R :=
  GroupTheory.commutatorMap

/-- The involution of `R[A_n(q)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def projectiveSpecialLinearGroupAlgebraInvolution (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] :
    ProjectiveSpecialLinearGroupAlgebras n K R →ₗ[R] ProjectiveSpecialLinearGroupAlgebras n K R :=
  GroupTheory.invol

/-- The conjugation action of `R[A_n(q)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def projectiveSpecialLinearGroupAlgebraConjugationAction (n : ℕ) (K : Type*) [Field K]
    (R : Type*) [CommRing R] :
    ProjectiveSpecialLinearGroupAlgebras n K R →ₗ[R] ProjectiveSpecialLinearGroupAlgebras n K R →ₗ[R] ProjectiveSpecialLinearGroupAlgebras n K R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[A_n(q)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def projectiveSpecialLinearGroupAlgebraGroupCommutator (n : ℕ) (K : Type*) [Field K]
    (R : Type*) [CommRing R] :
    ProjectiveSpecialLinearGroupAlgebras n K R →ₗ[R] ProjectiveSpecialLinearGroupAlgebras n K R →ₗ[R] ProjectiveSpecialLinearGroupAlgebras n K R :=
  SimpleGroupAlgebras.groupCommutatorMap (ProjectiveSpecialLinearGroups n K) R

end Catalogue
