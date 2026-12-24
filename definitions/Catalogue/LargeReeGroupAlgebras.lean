import Catalogue.LargeReeGroups
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000561 (Large Ree group algebras) and its maps M002096 (Group algebra multiplication for the large
Ree groups), M002097 (Group algebra squaring for the large Ree groups), M002098 (Group algebra
commutator for the large Ree groups), M002099 (Group algebra involution for the large Ree groups),
M002100 (Group algebra conjugation action for the large Ree groups), M002101 (Group commutator map
for the large Ree groups).

The group algebra `R[²F_4(q)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record O000517,
with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group
in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the
involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of
`OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[²F_4(q)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `²F_4(q)` and the product `e_g e_h := e_{gh}`. -/
abbrev LargeReeGroupAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (LargeReeGroups n)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[²F_4(q)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def LargeReeGroupAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] {N : ℕ}
    (e : LargeReeGroups n ≃ Fin N) : Basis (Fin N) R (LargeReeGroupAlgebras n R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[²F_4(q)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def largeReeGroupAlgebraMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    LargeReeGroupAlgebras n R →ₗ[R] LargeReeGroupAlgebras n R →ₗ[R] LargeReeGroupAlgebras n R :=
  LinearMap.mul R (LargeReeGroupAlgebras n R)

/-- Squaring `x ↦ x^2` in `R[²F_4(q)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def largeReeGroupAlgebraSquaring (n : ℕ) (R : Type*) [CommRing R] {N : ℕ} (e :
    LargeReeGroups n ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (LargeReeGroupAlgebras.basis n R e) (LargeReeGroupAlgebras.basis n R e) (LinearMap.mul R (LargeReeGroupAlgebras n R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[²F_4(q)]`. -/
noncomputable def largeReeGroupAlgebraCommutator (n : ℕ) (R : Type*) [CommRing R] :
    LargeReeGroupAlgebras n R →ₗ[R] LargeReeGroupAlgebras n R →ₗ[R] LargeReeGroupAlgebras n R :=
  GroupTheory.commutatorMap

/-- The involution of `R[²F_4(q)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def largeReeGroupAlgebraInvolution (n : ℕ) (R : Type*) [CommRing R] :
    LargeReeGroupAlgebras n R →ₗ[R] LargeReeGroupAlgebras n R :=
  GroupTheory.invol

/-- The conjugation action of `R[²F_4(q)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def largeReeGroupAlgebraConjugationAction (n : ℕ) (R : Type*) [CommRing R] :
    LargeReeGroupAlgebras n R →ₗ[R] LargeReeGroupAlgebras n R →ₗ[R] LargeReeGroupAlgebras n R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[²F_4(q)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def largeReeGroupAlgebraGroupCommutator (n : ℕ) (R : Type*) [CommRing R] :
    LargeReeGroupAlgebras n R →ₗ[R] LargeReeGroupAlgebras n R →ₗ[R] LargeReeGroupAlgebras n R :=
  SimpleGroupAlgebras.groupCommutatorMap (LargeReeGroups n) R

end Catalogue
