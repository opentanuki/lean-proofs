import Catalogue.ChevalleyGroupsE7
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000551 (Group algebras of the Chevalley groups of type E7) and its maps M002036 (Group algebra
multiplication for the Chevalley groups of type E7), M002037 (Group algebra squaring for the
Chevalley groups of type E7), M002038 (Group algebra commutator for the Chevalley groups of type
E7), M002039 (Group algebra involution for the Chevalley groups of type E7), M002040 (Group algebra
conjugation action for the Chevalley groups of type E7), M002041 (Group commutator map for the
Chevalley groups of type E7).

The group algebra `R[E_7(q)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record O000507,
with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group
in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the
involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of
`OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[E_7(q)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `E_7(q)` and the product `e_g e_h := e_{gh}`. -/
abbrev ChevalleyGroupAlgebrasE7 (K : Type*) [Field K] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (ChevalleyGroupsE7 K)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[E_7(q)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def ChevalleyGroupAlgebrasE7.basis (K : Type*) [Field K] (R : Type*) [CommRing R] {N :
    ℕ}
    (e : ChevalleyGroupsE7 K ≃ Fin N) : Basis (Fin N) R (ChevalleyGroupAlgebrasE7 K R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[E_7(q)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def chevalleyGroupAlgebraE7Multiplication (K : Type*) [Field K] (R : Type*) [CommRing
    R] :
    ChevalleyGroupAlgebrasE7 K R →ₗ[R] ChevalleyGroupAlgebrasE7 K R →ₗ[R] ChevalleyGroupAlgebrasE7 K R :=
  LinearMap.mul R (ChevalleyGroupAlgebrasE7 K R)

/-- Squaring `x ↦ x^2` in `R[E_7(q)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def chevalleyGroupAlgebraE7Squaring (K : Type*) [Field K] (R : Type*) [CommRing R] {N
    : ℕ} (e : ChevalleyGroupsE7 K ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (ChevalleyGroupAlgebrasE7.basis K R e) (ChevalleyGroupAlgebrasE7.basis K R e) (LinearMap.mul R (ChevalleyGroupAlgebrasE7 K R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[E_7(q)]`. -/
noncomputable def chevalleyGroupAlgebraE7Commutator (K : Type*) [Field K] (R : Type*) [CommRing R] :
    ChevalleyGroupAlgebrasE7 K R →ₗ[R] ChevalleyGroupAlgebrasE7 K R →ₗ[R] ChevalleyGroupAlgebrasE7 K R :=
  GroupTheory.commutatorMap

/-- The involution of `R[E_7(q)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def chevalleyGroupAlgebraE7Involution (K : Type*) [Field K] (R : Type*) [CommRing R] :
    ChevalleyGroupAlgebrasE7 K R →ₗ[R] ChevalleyGroupAlgebrasE7 K R :=
  GroupTheory.invol

/-- The conjugation action of `R[E_7(q)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def chevalleyGroupAlgebraE7ConjugationAction (K : Type*) [Field K] (R : Type*)
    [CommRing R] :
    ChevalleyGroupAlgebrasE7 K R →ₗ[R] ChevalleyGroupAlgebrasE7 K R →ₗ[R] ChevalleyGroupAlgebrasE7 K R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[E_7(q)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def chevalleyGroupAlgebraE7GroupCommutator (K : Type*) [Field K] (R : Type*) [CommRing
    R] :
    ChevalleyGroupAlgebrasE7 K R →ₗ[R] ChevalleyGroupAlgebrasE7 K R →ₗ[R] ChevalleyGroupAlgebrasE7 K R :=
  SimpleGroupAlgebras.groupCommutatorMap (ChevalleyGroupsE7 K) R

end Catalogue
