import Catalogue.ChevalleyGroupsG2
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000554 (Group algebras of the Chevalley groups of type G2) and its maps M002054 (Group algebra
multiplication for the Chevalley groups of type G2), M002055 (Group algebra squaring for the
Chevalley groups of type G2), M002056 (Group algebra commutator for the Chevalley groups of type
G2), M002057 (Group algebra involution for the Chevalley groups of type G2), M002058 (Group algebra
conjugation action for the Chevalley groups of type G2), M002059 (Group commutator map for the
Chevalley groups of type G2).

The group algebra `R[G_2(q)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record O000510,
with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group
in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the
involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of
`OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[G_2(q)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `G_2(q)` and the product `e_g e_h := e_{gh}`. -/
abbrev ChevalleyGroupAlgebrasG2 (K : Type*) [Field K] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (ChevalleyGroupsG2 K)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[G_2(q)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def ChevalleyGroupAlgebrasG2.basis (K : Type*) [Field K] (R : Type*) [CommRing R] {N :
    ℕ}
    (e : ChevalleyGroupsG2 K ≃ Fin N) : Basis (Fin N) R (ChevalleyGroupAlgebrasG2 K R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[G_2(q)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def chevalleyGroupAlgebraG2Multiplication (K : Type*) [Field K] (R : Type*) [CommRing
    R] :
    ChevalleyGroupAlgebrasG2 K R →ₗ[R] ChevalleyGroupAlgebrasG2 K R →ₗ[R] ChevalleyGroupAlgebrasG2 K R :=
  LinearMap.mul R (ChevalleyGroupAlgebrasG2 K R)

/-- Squaring `x ↦ x^2` in `R[G_2(q)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def chevalleyGroupAlgebraG2Squaring (K : Type*) [Field K] (R : Type*) [CommRing R] {N
    : ℕ} (e : ChevalleyGroupsG2 K ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (ChevalleyGroupAlgebrasG2.basis K R e) (ChevalleyGroupAlgebrasG2.basis K R e) (LinearMap.mul R (ChevalleyGroupAlgebrasG2 K R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[G_2(q)]`. -/
noncomputable def chevalleyGroupAlgebraG2Commutator (K : Type*) [Field K] (R : Type*) [CommRing R] :
    ChevalleyGroupAlgebrasG2 K R →ₗ[R] ChevalleyGroupAlgebrasG2 K R →ₗ[R] ChevalleyGroupAlgebrasG2 K R :=
  GroupTheory.commutatorMap

/-- The involution of `R[G_2(q)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def chevalleyGroupAlgebraG2Involution (K : Type*) [Field K] (R : Type*) [CommRing R] :
    ChevalleyGroupAlgebrasG2 K R →ₗ[R] ChevalleyGroupAlgebrasG2 K R :=
  GroupTheory.invol

/-- The conjugation action of `R[G_2(q)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def chevalleyGroupAlgebraG2ConjugationAction (K : Type*) [Field K] (R : Type*)
    [CommRing R] :
    ChevalleyGroupAlgebrasG2 K R →ₗ[R] ChevalleyGroupAlgebrasG2 K R →ₗ[R] ChevalleyGroupAlgebrasG2 K R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[G_2(q)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def chevalleyGroupAlgebraG2GroupCommutator (K : Type*) [Field K] (R : Type*) [CommRing
    R] :
    ChevalleyGroupAlgebrasG2 K R →ₗ[R] ChevalleyGroupAlgebrasG2 K R →ₗ[R] ChevalleyGroupAlgebrasG2 K R :=
  SimpleGroupAlgebras.groupCommutatorMap (ChevalleyGroupsG2 K) R

end Catalogue
