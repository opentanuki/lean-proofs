import Catalogue.ChevalleyGroupsE6
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000550 (Group algebras of the Chevalley groups of type E6) and its maps M002030 (Group algebra
multiplication for the Chevalley groups of type E6), M002031 (Group algebra squaring for the
Chevalley groups of type E6), M002032 (Group algebra commutator for the Chevalley groups of type
E6), M002033 (Group algebra involution for the Chevalley groups of type E6), M002034 (Group algebra
conjugation action for the Chevalley groups of type E6), M002035 (Group commutator map for the
Chevalley groups of type E6).

The group algebra `R[E_6(q)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record O000506,
with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group
in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the
involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of
`OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[E_6(q)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `E_6(q)` and the product `e_g e_h := e_{gh}`. -/
abbrev ChevalleyGroupAlgebrasE6 (K : Type*) [Field K] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (ChevalleyGroupsE6 K)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[E_6(q)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def ChevalleyGroupAlgebrasE6.basis (K : Type*) [Field K] (R : Type*) [CommRing R] {N :
    ℕ}
    (e : ChevalleyGroupsE6 K ≃ Fin N) : Basis (Fin N) R (ChevalleyGroupAlgebrasE6 K R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[E_6(q)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def chevalleyGroupAlgebraE6Multiplication (K : Type*) [Field K] (R : Type*) [CommRing
    R] :
    ChevalleyGroupAlgebrasE6 K R →ₗ[R] ChevalleyGroupAlgebrasE6 K R →ₗ[R] ChevalleyGroupAlgebrasE6 K R :=
  LinearMap.mul R (ChevalleyGroupAlgebrasE6 K R)

/-- Squaring `x ↦ x^2` in `R[E_6(q)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def chevalleyGroupAlgebraE6Squaring (K : Type*) [Field K] (R : Type*) [CommRing R] {N
    : ℕ} (e : ChevalleyGroupsE6 K ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (ChevalleyGroupAlgebrasE6.basis K R e) (ChevalleyGroupAlgebrasE6.basis K R e) (LinearMap.mul R (ChevalleyGroupAlgebrasE6 K R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[E_6(q)]`. -/
noncomputable def chevalleyGroupAlgebraE6Commutator (K : Type*) [Field K] (R : Type*) [CommRing R] :
    ChevalleyGroupAlgebrasE6 K R →ₗ[R] ChevalleyGroupAlgebrasE6 K R →ₗ[R] ChevalleyGroupAlgebrasE6 K R :=
  GroupTheory.commutatorMap

/-- The involution of `R[E_6(q)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def chevalleyGroupAlgebraE6Involution (K : Type*) [Field K] (R : Type*) [CommRing R] :
    ChevalleyGroupAlgebrasE6 K R →ₗ[R] ChevalleyGroupAlgebrasE6 K R :=
  GroupTheory.invol

/-- The conjugation action of `R[E_6(q)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def chevalleyGroupAlgebraE6ConjugationAction (K : Type*) [Field K] (R : Type*)
    [CommRing R] :
    ChevalleyGroupAlgebrasE6 K R →ₗ[R] ChevalleyGroupAlgebrasE6 K R →ₗ[R] ChevalleyGroupAlgebrasE6 K R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[E_6(q)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def chevalleyGroupAlgebraE6GroupCommutator (K : Type*) [Field K] (R : Type*) [CommRing
    R] :
    ChevalleyGroupAlgebrasE6 K R →ₗ[R] ChevalleyGroupAlgebrasE6 K R →ₗ[R] ChevalleyGroupAlgebrasE6 K R :=
  SimpleGroupAlgebras.groupCommutatorMap (ChevalleyGroupsE6 K) R

end Catalogue
