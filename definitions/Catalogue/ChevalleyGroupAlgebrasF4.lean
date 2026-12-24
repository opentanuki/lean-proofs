import Catalogue.ChevalleyGroupsF4
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000553 (Group algebras of the Chevalley groups of type F4) and its maps M002048 (Group algebra
multiplication for the Chevalley groups of type F4), M002049 (Group algebra squaring for the
Chevalley groups of type F4), M002050 (Group algebra commutator for the Chevalley groups of type
F4), M002051 (Group algebra involution for the Chevalley groups of type F4), M002052 (Group algebra
conjugation action for the Chevalley groups of type F4), M002053 (Group commutator map for the
Chevalley groups of type F4).

The group algebra `R[F_4(q)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record O000509,
with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group
in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the
involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of
`OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[F_4(q)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `F_4(q)` and the product `e_g e_h := e_{gh}`. -/
abbrev ChevalleyGroupAlgebrasF4 (K : Type*) [Field K] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (ChevalleyGroupsF4 K)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[F_4(q)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def ChevalleyGroupAlgebrasF4.basis (K : Type*) [Field K] (R : Type*) [CommRing R] {N :
    ℕ}
    (e : ChevalleyGroupsF4 K ≃ Fin N) : Basis (Fin N) R (ChevalleyGroupAlgebrasF4 K R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[F_4(q)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def chevalleyGroupAlgebraF4Multiplication (K : Type*) [Field K] (R : Type*) [CommRing
    R] :
    ChevalleyGroupAlgebrasF4 K R →ₗ[R] ChevalleyGroupAlgebrasF4 K R →ₗ[R] ChevalleyGroupAlgebrasF4 K R :=
  LinearMap.mul R (ChevalleyGroupAlgebrasF4 K R)

/-- Squaring `x ↦ x^2` in `R[F_4(q)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def chevalleyGroupAlgebraF4Squaring (K : Type*) [Field K] (R : Type*) [CommRing R] {N
    : ℕ} (e : ChevalleyGroupsF4 K ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (ChevalleyGroupAlgebrasF4.basis K R e) (ChevalleyGroupAlgebrasF4.basis K R e) (LinearMap.mul R (ChevalleyGroupAlgebrasF4 K R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[F_4(q)]`. -/
noncomputable def chevalleyGroupAlgebraF4Commutator (K : Type*) [Field K] (R : Type*) [CommRing R] :
    ChevalleyGroupAlgebrasF4 K R →ₗ[R] ChevalleyGroupAlgebrasF4 K R →ₗ[R] ChevalleyGroupAlgebrasF4 K R :=
  GroupTheory.commutatorMap

/-- The involution of `R[F_4(q)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def chevalleyGroupAlgebraF4Involution (K : Type*) [Field K] (R : Type*) [CommRing R] :
    ChevalleyGroupAlgebrasF4 K R →ₗ[R] ChevalleyGroupAlgebrasF4 K R :=
  GroupTheory.invol

/-- The conjugation action of `R[F_4(q)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def chevalleyGroupAlgebraF4ConjugationAction (K : Type*) [Field K] (R : Type*)
    [CommRing R] :
    ChevalleyGroupAlgebrasF4 K R →ₗ[R] ChevalleyGroupAlgebrasF4 K R →ₗ[R] ChevalleyGroupAlgebrasF4 K R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[F_4(q)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def chevalleyGroupAlgebraF4GroupCommutator (K : Type*) [Field K] (R : Type*) [CommRing
    R] :
    ChevalleyGroupAlgebrasF4 K R →ₗ[R] ChevalleyGroupAlgebrasF4 K R →ₗ[R] ChevalleyGroupAlgebrasF4 K R :=
  SimpleGroupAlgebras.groupCommutatorMap (ChevalleyGroupsF4 K) R

end Catalogue
