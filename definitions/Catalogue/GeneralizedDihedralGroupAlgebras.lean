import Catalogue.GeneralizedDihedralGroups
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000761 (Group algebras of the generalized dihedral groups) and its maps M002400 (Group algebra multiplication), M002401 (Group algebra squaring), M002402 (Group algebra commutator), M002403 (Group algebra involution), M002404 (Group algebra conjugation action), M002405 (Group commutator map).

The group algebra `R[G]` is Mathlib's `MonoidAlgebra R G` for the generalized dihedral group `Dih(A)` of its record, with the product `e_g e_h := e_{gh}` extended bilinearly. For an enumeration `e : A ≃ Fin M` of `A`, the basis lists the elements `(a, b)` with `(a, b)` at the position `e a + M b`, counting from `0`. The commutator, the involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of `OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is `Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[G]` of the generalized dihedral group `Dih(A)` over a commutative ring `R`: the free `R`-module with basis `e_g` for the elements `g` of the group and the product `e_g e_h := e_{gh}`. -/
abbrev GeneralizedDihedralGroupAlgebras (A : Type*) [AddCommGroup A] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (GeneralizedDihedralGroups A)

/-- The numbering of the elements `(a, b)` of `Dih(A)` for an enumeration `e : A ≃ Fin M`, with `(a, b)` at the position `e a + M b`. -/
def GeneralizedDihedralGroupAlgebras.order (A : Type*) {M : ℕ} (e : A ≃ Fin M) : GeneralizedDihedralGroups A ≃ Fin (2 * M) :=
  GeneralizedDihedralGroups.equivProd.trans <| (e.prodCongr (ZMod.finEquiv 2).symm.toEquiv).trans <|
    (Equiv.prodComm _ _).trans finProdFinEquiv

/-- The basis `e_g` of `R[G]` in the numbering `GeneralizedDihedralGroupAlgebras.order`. -/
noncomputable def GeneralizedDihedralGroupAlgebras.basis (A : Type*) [AddCommGroup A] (R : Type*) [CommRing R] {M : ℕ} (e : A ≃ Fin M) :
    Basis (Fin (2 * M)) R (GeneralizedDihedralGroupAlgebras A R) :=
  (MonoidAlgebra.basis _ R).reindex (GeneralizedDihedralGroupAlgebras.order A e)

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[G]`, whose coordinates are `z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def generalizedDihedralGroupAlgebraMultiplication (A : Type*) [AddCommGroup A] (R : Type*) [CommRing R] :
    GeneralizedDihedralGroupAlgebras A R →ₗ[R] GeneralizedDihedralGroupAlgebras A R →ₗ[R] GeneralizedDihedralGroupAlgebras A R :=
  LinearMap.mul R (GeneralizedDihedralGroupAlgebras A R)

/-- Squaring `x ↦ x^2` in `R[G]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}` in the basis of the record, as polynomials in those of `x`. -/
noncomputable def generalizedDihedralGroupAlgebraSquaring (A : Type*) [AddCommGroup A] (R : Type*) [CommRing R] {M : ℕ} (e : A ≃ Fin M) :
    Fin (2 * M) → MvPolynomial (Fin (2 * M)) R :=
  diagonalPolynomial (GeneralizedDihedralGroupAlgebras.basis A R e) (GeneralizedDihedralGroupAlgebras.basis A R e) (LinearMap.mul R (GeneralizedDihedralGroupAlgebras A R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[G]`. -/
noncomputable def generalizedDihedralGroupAlgebraCommutator (A : Type*) [AddCommGroup A] (R : Type*) [CommRing R] :
    GeneralizedDihedralGroupAlgebras A R →ₗ[R] GeneralizedDihedralGroupAlgebras A R →ₗ[R] GeneralizedDihedralGroupAlgebras A R :=
  GroupTheory.commutatorMap

/-- The involution of `R[G]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def generalizedDihedralGroupAlgebraInvolution (A : Type*) [AddCommGroup A] (R : Type*) [CommRing R] :
    GeneralizedDihedralGroupAlgebras A R →ₗ[R] GeneralizedDihedralGroupAlgebras A R :=
  GroupTheory.invol

/-- The conjugation action of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def generalizedDihedralGroupAlgebraConjugationAction (A : Type*) [AddCommGroup A] (R : Type*) [CommRing R] :
    GeneralizedDihedralGroupAlgebras A R →ₗ[R] GeneralizedDihedralGroupAlgebras A R →ₗ[R] GeneralizedDihedralGroupAlgebras A R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{g⁻¹h⁻¹gh}`. -/
noncomputable def generalizedDihedralGroupAlgebraGroupCommutator (A : Type*) [AddCommGroup A] (R : Type*) [CommRing R] :
    GeneralizedDihedralGroupAlgebras A R →ₗ[R] GeneralizedDihedralGroupAlgebras A R →ₗ[R] GeneralizedDihedralGroupAlgebras A R :=
  SimpleGroupAlgebras.groupCommutatorMap (GeneralizedDihedralGroups A) R

end Catalogue
