import Catalogue.MinusTypeOrthogonalGroups
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000556 (Minus-type orthogonal group algebras) and its maps M002066 (Group algebra multiplication
for the minus-type orthogonal groups), M002067 (Group algebra squaring for the minus-type orthogonal
groups), M002068 (Group algebra commutator for the minus-type orthogonal groups), M002069 (Group
algebra involution for the minus-type orthogonal groups), M002070 (Group algebra conjugation action
for the minus-type orthogonal groups), M002071 (Group commutator map for the minus-type orthogonal
groups).

The group algebra `R[²D_n(q²)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record
O000512, with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of
the group in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The
commutator, the involution, and the conjugation action are the maps `commutatorMap`, `invol`, and
`conjAction` of `OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[²D_n(q²)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `²D_n(q²)` and the product `e_g e_h := e_{gh}`. -/
abbrev MinusTypeOrthogonalGroupAlgebras (n : ℕ) (K : Type*) [Field K] (a : K) (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (MinusTypeOrthogonalGroups n K a)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[²D_n(q²)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def MinusTypeOrthogonalGroupAlgebras.basis (n : ℕ) (K : Type*) [Field K] (a : K) (R :
    Type*) [CommRing R] {N : ℕ}
    (e : MinusTypeOrthogonalGroups n K a ≃ Fin N) : Basis (Fin N) R (MinusTypeOrthogonalGroupAlgebras n K a R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[²D_n(q²)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def minusTypeOrthogonalGroupAlgebraMultiplication (n : ℕ) (K : Type*) [Field K] (a :
    K) (R : Type*) [CommRing R] :
    MinusTypeOrthogonalGroupAlgebras n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebras n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebras n K a R :=
  LinearMap.mul R (MinusTypeOrthogonalGroupAlgebras n K a R)

/-- Squaring `x ↦ x^2` in `R[²D_n(q²)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def minusTypeOrthogonalGroupAlgebraSquaring (n : ℕ) (K : Type*) [Field K] (a : K) (R :
    Type*) [CommRing R] {N : ℕ} (e : MinusTypeOrthogonalGroups n K a ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (MinusTypeOrthogonalGroupAlgebras.basis n K a R e) (MinusTypeOrthogonalGroupAlgebras.basis n K a R e) (LinearMap.mul R (MinusTypeOrthogonalGroupAlgebras n K a R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[²D_n(q²)]`. -/
noncomputable def minusTypeOrthogonalGroupAlgebraCommutator (n : ℕ) (K : Type*) [Field K] (a : K) (R
    : Type*) [CommRing R] :
    MinusTypeOrthogonalGroupAlgebras n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebras n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebras n K a R :=
  GroupTheory.commutatorMap

/-- The involution of `R[²D_n(q²)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def minusTypeOrthogonalGroupAlgebraInvolution (n : ℕ) (K : Type*) [Field K] (a : K) (R
    : Type*) [CommRing R] :
    MinusTypeOrthogonalGroupAlgebras n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebras n K a R :=
  GroupTheory.invol

/-- The conjugation action of `R[²D_n(q²)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def minusTypeOrthogonalGroupAlgebraConjugationAction (n : ℕ) (K : Type*) [Field K] (a
    : K) (R : Type*) [CommRing R] :
    MinusTypeOrthogonalGroupAlgebras n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebras n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebras n K a R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[²D_n(q²)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def minusTypeOrthogonalGroupAlgebraGroupCommutator (n : ℕ) (K : Type*) [Field K] (a :
    K) (R : Type*) [CommRing R] :
    MinusTypeOrthogonalGroupAlgebras n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebras n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebras n K a R :=
  SimpleGroupAlgebras.groupCommutatorMap (MinusTypeOrthogonalGroups n K a) R

end Catalogue
