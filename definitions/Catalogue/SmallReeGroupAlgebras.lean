import Catalogue.SmallReeGroups
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000560 (Small Ree group algebras) and its maps M002090 (Group algebra multiplication for the small
Ree groups), M002091 (Group algebra squaring for the small Ree groups), M002092 (Group algebra
commutator for the small Ree groups), M002093 (Group algebra involution for the small Ree groups),
M002094 (Group algebra conjugation action for the small Ree groups), M002095 (Group commutator map
for the small Ree groups).

The group algebra `R[²G_2(q)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record O000516,
with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group
in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the
involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of
`OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[²G_2(q)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `²G_2(q)` and the product `e_g e_h := e_{gh}`. -/
abbrev SmallReeGroupAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (SmallReeGroups n)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[²G_2(q)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def SmallReeGroupAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] {N : ℕ}
    (e : SmallReeGroups n ≃ Fin N) : Basis (Fin N) R (SmallReeGroupAlgebras n R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[²G_2(q)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def smallReeGroupAlgebraMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    SmallReeGroupAlgebras n R →ₗ[R] SmallReeGroupAlgebras n R →ₗ[R] SmallReeGroupAlgebras n R :=
  LinearMap.mul R (SmallReeGroupAlgebras n R)

/-- Squaring `x ↦ x^2` in `R[²G_2(q)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def smallReeGroupAlgebraSquaring (n : ℕ) (R : Type*) [CommRing R] {N : ℕ} (e :
    SmallReeGroups n ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (SmallReeGroupAlgebras.basis n R e) (SmallReeGroupAlgebras.basis n R e) (LinearMap.mul R (SmallReeGroupAlgebras n R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[²G_2(q)]`. -/
noncomputable def smallReeGroupAlgebraCommutator (n : ℕ) (R : Type*) [CommRing R] :
    SmallReeGroupAlgebras n R →ₗ[R] SmallReeGroupAlgebras n R →ₗ[R] SmallReeGroupAlgebras n R :=
  GroupTheory.commutatorMap

/-- The involution of `R[²G_2(q)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def smallReeGroupAlgebraInvolution (n : ℕ) (R : Type*) [CommRing R] :
    SmallReeGroupAlgebras n R →ₗ[R] SmallReeGroupAlgebras n R :=
  GroupTheory.invol

/-- The conjugation action of `R[²G_2(q)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def smallReeGroupAlgebraConjugationAction (n : ℕ) (R : Type*) [CommRing R] :
    SmallReeGroupAlgebras n R →ₗ[R] SmallReeGroupAlgebras n R →ₗ[R] SmallReeGroupAlgebras n R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[²G_2(q)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def smallReeGroupAlgebraGroupCommutator (n : ℕ) (R : Type*) [CommRing R] :
    SmallReeGroupAlgebras n R →ₗ[R] SmallReeGroupAlgebras n R →ₗ[R] SmallReeGroupAlgebras n R :=
  SimpleGroupAlgebras.groupCommutatorMap (SmallReeGroups n) R

end Catalogue
