import Catalogue.PlusTypeOrthogonalGroups
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000549 (Plus-type orthogonal group algebras) and its maps M002024 (Group algebra multiplication for
the plus-type orthogonal groups), M002025 (Group algebra squaring for the plus-type orthogonal
groups), M002026 (Group algebra commutator for the plus-type orthogonal groups), M002027 (Group
algebra involution for the plus-type orthogonal groups), M002028 (Group algebra conjugation action
for the plus-type orthogonal groups), M002029 (Group commutator map for the plus-type orthogonal
groups).

The group algebra `R[D_n(q)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record O000505,
with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group
in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the
involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of
`OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[D_n(q)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `D_n(q)` and the product `e_g e_h := e_{gh}`. -/
abbrev PlusTypeOrthogonalGroupAlgebras (n : ℕ) (K : Type*) [Field K] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (PlusTypeOrthogonalGroups n K)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[D_n(q)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def PlusTypeOrthogonalGroupAlgebras.basis (n : ℕ) (K : Type*) [Field K] (R : Type*)
    [CommRing R] {N : ℕ}
    (e : PlusTypeOrthogonalGroups n K ≃ Fin N) : Basis (Fin N) R (PlusTypeOrthogonalGroupAlgebras n K R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[D_n(q)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def plusTypeOrthogonalGroupAlgebraMultiplication (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] :
    PlusTypeOrthogonalGroupAlgebras n K R →ₗ[R] PlusTypeOrthogonalGroupAlgebras n K R →ₗ[R] PlusTypeOrthogonalGroupAlgebras n K R :=
  LinearMap.mul R (PlusTypeOrthogonalGroupAlgebras n K R)

/-- Squaring `x ↦ x^2` in `R[D_n(q)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def plusTypeOrthogonalGroupAlgebraSquaring (n : ℕ) (K : Type*) [Field K] (R : Type*)
    [CommRing R] {N : ℕ} (e : PlusTypeOrthogonalGroups n K ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (PlusTypeOrthogonalGroupAlgebras.basis n K R e) (PlusTypeOrthogonalGroupAlgebras.basis n K R e) (LinearMap.mul R (PlusTypeOrthogonalGroupAlgebras n K R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[D_n(q)]`. -/
noncomputable def plusTypeOrthogonalGroupAlgebraCommutator (n : ℕ) (K : Type*) [Field K] (R : Type*)
    [CommRing R] :
    PlusTypeOrthogonalGroupAlgebras n K R →ₗ[R] PlusTypeOrthogonalGroupAlgebras n K R →ₗ[R] PlusTypeOrthogonalGroupAlgebras n K R :=
  GroupTheory.commutatorMap

/-- The involution of `R[D_n(q)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def plusTypeOrthogonalGroupAlgebraInvolution (n : ℕ) (K : Type*) [Field K] (R : Type*)
    [CommRing R] :
    PlusTypeOrthogonalGroupAlgebras n K R →ₗ[R] PlusTypeOrthogonalGroupAlgebras n K R :=
  GroupTheory.invol

/-- The conjugation action of `R[D_n(q)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def plusTypeOrthogonalGroupAlgebraConjugationAction (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] :
    PlusTypeOrthogonalGroupAlgebras n K R →ₗ[R] PlusTypeOrthogonalGroupAlgebras n K R →ₗ[R] PlusTypeOrthogonalGroupAlgebras n K R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[D_n(q)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def plusTypeOrthogonalGroupAlgebraGroupCommutator (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] :
    PlusTypeOrthogonalGroupAlgebras n K R →ₗ[R] PlusTypeOrthogonalGroupAlgebras n K R →ₗ[R] PlusTypeOrthogonalGroupAlgebras n K R :=
  SimpleGroupAlgebras.groupCommutatorMap (PlusTypeOrthogonalGroups n K) R

end Catalogue
