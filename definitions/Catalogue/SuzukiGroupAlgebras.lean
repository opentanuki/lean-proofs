import Catalogue.SuzukiGroups
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000559 (Suzuki group algebras) and its maps M002084 (Group algebra multiplication for the Suzuki
groups), M002085 (Group algebra squaring for the Suzuki groups), M002086 (Group algebra commutator
for the Suzuki groups), M002087 (Group algebra involution for the Suzuki groups), M002088 (Group
algebra conjugation action for the Suzuki groups), M002089 (Group commutator map for the Suzuki
groups).

The group algebra `R[²B_2(q)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record O000515,
with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group
in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the
involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of
`OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[²B_2(q)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `²B_2(q)` and the product `e_g e_h := e_{gh}`. -/
abbrev SuzukiGroupAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (SuzukiGroups n)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[²B_2(q)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def SuzukiGroupAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] {N : ℕ}
    (e : SuzukiGroups n ≃ Fin N) : Basis (Fin N) R (SuzukiGroupAlgebras n R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[²B_2(q)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def suzukiGroupAlgebraMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    SuzukiGroupAlgebras n R →ₗ[R] SuzukiGroupAlgebras n R →ₗ[R] SuzukiGroupAlgebras n R :=
  LinearMap.mul R (SuzukiGroupAlgebras n R)

/-- Squaring `x ↦ x^2` in `R[²B_2(q)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def suzukiGroupAlgebraSquaring (n : ℕ) (R : Type*) [CommRing R] {N : ℕ} (e :
    SuzukiGroups n ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (SuzukiGroupAlgebras.basis n R e) (SuzukiGroupAlgebras.basis n R e) (LinearMap.mul R (SuzukiGroupAlgebras n R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[²B_2(q)]`. -/
noncomputable def suzukiGroupAlgebraCommutator (n : ℕ) (R : Type*) [CommRing R] :
    SuzukiGroupAlgebras n R →ₗ[R] SuzukiGroupAlgebras n R →ₗ[R] SuzukiGroupAlgebras n R :=
  GroupTheory.commutatorMap

/-- The involution of `R[²B_2(q)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def suzukiGroupAlgebraInvolution (n : ℕ) (R : Type*) [CommRing R] :
    SuzukiGroupAlgebras n R →ₗ[R] SuzukiGroupAlgebras n R :=
  GroupTheory.invol

/-- The conjugation action of `R[²B_2(q)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def suzukiGroupAlgebraConjugationAction (n : ℕ) (R : Type*) [CommRing R] :
    SuzukiGroupAlgebras n R →ₗ[R] SuzukiGroupAlgebras n R →ₗ[R] SuzukiGroupAlgebras n R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[²B_2(q)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def suzukiGroupAlgebraGroupCommutator (n : ℕ) (R : Type*) [CommRing R] :
    SuzukiGroupAlgebras n R →ₗ[R] SuzukiGroupAlgebras n R →ₗ[R] SuzukiGroupAlgebras n R :=
  SimpleGroupAlgebras.groupCommutatorMap (SuzukiGroups n) R

end Catalogue
