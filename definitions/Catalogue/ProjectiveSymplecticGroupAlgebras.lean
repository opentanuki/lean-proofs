import Catalogue.ProjectiveSymplecticGroups
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000548 (Projective symplectic group algebras) and its maps M002018 (Group algebra multiplication
for the projective symplectic groups), M002019 (Group algebra squaring for the projective symplectic
groups), M002020 (Group algebra commutator for the projective symplectic groups), M002021 (Group
algebra involution for the projective symplectic groups), M002022 (Group algebra conjugation action
for the projective symplectic groups), M002023 (Group commutator map for the projective symplectic
groups).

The group algebra `R[C_n(q)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record O000504,
with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group
in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the
involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of
`OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[C_n(q)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `C_n(q)` and the product `e_g e_h := e_{gh}`. -/
abbrev ProjectiveSymplecticGroupAlgebras (n : ℕ) (K : Type*) [Field K] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (ProjectiveSymplecticGroups n K)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[C_n(q)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def ProjectiveSymplecticGroupAlgebras.basis (n : ℕ) (K : Type*) [Field K] (R : Type*)
    [CommRing R] {N : ℕ}
    (e : ProjectiveSymplecticGroups n K ≃ Fin N) : Basis (Fin N) R (ProjectiveSymplecticGroupAlgebras n K R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[C_n(q)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def projectiveSymplecticGroupAlgebraMultiplication (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] :
    ProjectiveSymplecticGroupAlgebras n K R →ₗ[R] ProjectiveSymplecticGroupAlgebras n K R →ₗ[R] ProjectiveSymplecticGroupAlgebras n K R :=
  LinearMap.mul R (ProjectiveSymplecticGroupAlgebras n K R)

/-- Squaring `x ↦ x^2` in `R[C_n(q)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def projectiveSymplecticGroupAlgebraSquaring (n : ℕ) (K : Type*) [Field K] (R : Type*)
    [CommRing R] {N : ℕ} (e : ProjectiveSymplecticGroups n K ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (ProjectiveSymplecticGroupAlgebras.basis n K R e) (ProjectiveSymplecticGroupAlgebras.basis n K R e) (LinearMap.mul R (ProjectiveSymplecticGroupAlgebras n K R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[C_n(q)]`. -/
noncomputable def projectiveSymplecticGroupAlgebraCommutator (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] :
    ProjectiveSymplecticGroupAlgebras n K R →ₗ[R] ProjectiveSymplecticGroupAlgebras n K R →ₗ[R] ProjectiveSymplecticGroupAlgebras n K R :=
  GroupTheory.commutatorMap

/-- The involution of `R[C_n(q)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def projectiveSymplecticGroupAlgebraInvolution (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] :
    ProjectiveSymplecticGroupAlgebras n K R →ₗ[R] ProjectiveSymplecticGroupAlgebras n K R :=
  GroupTheory.invol

/-- The conjugation action of `R[C_n(q)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def projectiveSymplecticGroupAlgebraConjugationAction (n : ℕ) (K : Type*) [Field K] (R
    : Type*) [CommRing R] :
    ProjectiveSymplecticGroupAlgebras n K R →ₗ[R] ProjectiveSymplecticGroupAlgebras n K R →ₗ[R] ProjectiveSymplecticGroupAlgebras n K R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[C_n(q)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def projectiveSymplecticGroupAlgebraGroupCommutator (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] :
    ProjectiveSymplecticGroupAlgebras n K R →ₗ[R] ProjectiveSymplecticGroupAlgebras n K R →ₗ[R] ProjectiveSymplecticGroupAlgebras n K R :=
  SimpleGroupAlgebras.groupCommutatorMap (ProjectiveSymplecticGroups n K) R

end Catalogue
