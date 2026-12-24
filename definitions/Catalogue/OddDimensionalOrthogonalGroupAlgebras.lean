import Catalogue.OddDimensionalOrthogonalGroups
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000547 (Odd-dimensional orthogonal group algebras) and its maps M002012 (Group algebra
multiplication for the odd-dimensional orthogonal groups), M002013 (Group algebra squaring for the
odd-dimensional orthogonal groups), M002014 (Group algebra commutator for the odd-dimensional
orthogonal groups), M002015 (Group algebra involution for the odd-dimensional orthogonal groups),
M002016 (Group algebra conjugation action for the odd-dimensional orthogonal groups), M002017 (Group
commutator map for the odd-dimensional orthogonal groups).

The group algebra `R[B_n(q)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record O000503,
with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group
in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the
involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of
`OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[B_n(q)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `B_n(q)` and the product `e_g e_h := e_{gh}`. -/
abbrev OddDimensionalOrthogonalGroupAlgebras (n : ℕ) (K : Type*) [Field K] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (OddDimensionalOrthogonalGroups n K)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[B_n(q)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def OddDimensionalOrthogonalGroupAlgebras.basis (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] {N : ℕ}
    (e : OddDimensionalOrthogonalGroups n K ≃ Fin N) : Basis (Fin N) R (OddDimensionalOrthogonalGroupAlgebras n K R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[B_n(q)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def oddDimensionalOrthogonalGroupAlgebraMultiplication (n : ℕ) (K : Type*) [Field K]
    (R : Type*) [CommRing R] :
    OddDimensionalOrthogonalGroupAlgebras n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebras n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebras n K R :=
  LinearMap.mul R (OddDimensionalOrthogonalGroupAlgebras n K R)

/-- Squaring `x ↦ x^2` in `R[B_n(q)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def oddDimensionalOrthogonalGroupAlgebraSquaring (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] {N : ℕ} (e : OddDimensionalOrthogonalGroups n K ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (OddDimensionalOrthogonalGroupAlgebras.basis n K R e) (OddDimensionalOrthogonalGroupAlgebras.basis n K R e) (LinearMap.mul R (OddDimensionalOrthogonalGroupAlgebras n K R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[B_n(q)]`. -/
noncomputable def oddDimensionalOrthogonalGroupAlgebraCommutator (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] :
    OddDimensionalOrthogonalGroupAlgebras n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebras n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebras n K R :=
  GroupTheory.commutatorMap

/-- The involution of `R[B_n(q)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def oddDimensionalOrthogonalGroupAlgebraInvolution (n : ℕ) (K : Type*) [Field K] (R :
    Type*) [CommRing R] :
    OddDimensionalOrthogonalGroupAlgebras n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebras n K R :=
  GroupTheory.invol

/-- The conjugation action of `R[B_n(q)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def oddDimensionalOrthogonalGroupAlgebraConjugationAction (n : ℕ) (K : Type*) [Field
    K] (R : Type*) [CommRing R] :
    OddDimensionalOrthogonalGroupAlgebras n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebras n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebras n K R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[B_n(q)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def oddDimensionalOrthogonalGroupAlgebraGroupCommutator (n : ℕ) (K : Type*) [Field K]
    (R : Type*) [CommRing R] :
    OddDimensionalOrthogonalGroupAlgebras n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebras n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebras n K R :=
  SimpleGroupAlgebras.groupCommutatorMap (OddDimensionalOrthogonalGroups n K) R

end Catalogue
