import Catalogue.MinusTypeOrthogonalGroupsOverFiniteFields
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000775 (Group algebras of the orthogonal groups) and its maps M002484 (Group algebra multiplication), M002485 (Group algebra squaring), M002486 (Group algebra commutator), M002487 (Group algebra involution), M002488 (Group algebra conjugation action), M002489 (Group commutator map).

The group algebra `R[G]` is Mathlib's `MonoidAlgebra R G` for the orthogonal group `O^-_{2n}(K)` of its record, with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of `OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is `Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[G]` of the orthogonal group `O^-_{2n}(K)` over a commutative ring `R`: the free `R`-module with basis `e_g` for the elements `g` of the group and the product `e_g e_h := e_{gh}`. -/
abbrev MinusTypeOrthogonalGroupAlgebrasOverFiniteFields (n : ℕ) (K : Type) [Field K] (a : K) (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (MinusTypeOrthogonalGroupsOverFiniteFields n K a)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[G]` for the elements of the group listed in the order `e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def MinusTypeOrthogonalGroupAlgebrasOverFiniteFields.basis (n : ℕ) (K : Type) [Field K] (a : K) (R : Type*) [CommRing R] {N : ℕ} (e : MinusTypeOrthogonalGroupsOverFiniteFields n K a ≃ Fin N) :
    Basis (Fin N) R (MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[G]`, whose coordinates are `z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def finiteMinusOrthogonalGroupAlgebraMultiplication (n : ℕ) (K : Type) [Field K] (a : K) (R : Type*) [CommRing R] :
    MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R :=
  LinearMap.mul R (MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R)

/-- Squaring `x ↦ x^2` in `R[G]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}` in the basis of the record, as polynomials in those of `x`. -/
noncomputable def finiteMinusOrthogonalGroupAlgebraSquaring (n : ℕ) (K : Type) [Field K] (a : K) (R : Type*) [CommRing R] {N : ℕ} (e : MinusTypeOrthogonalGroupsOverFiniteFields n K a ≃ Fin N) :
    Fin (N) → MvPolynomial (Fin (N)) R :=
  diagonalPolynomial (MinusTypeOrthogonalGroupAlgebrasOverFiniteFields.basis n K a R e) (MinusTypeOrthogonalGroupAlgebrasOverFiniteFields.basis n K a R e) (LinearMap.mul R (MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[G]`. -/
noncomputable def finiteMinusOrthogonalGroupAlgebraCommutator (n : ℕ) (K : Type) [Field K] (a : K) (R : Type*) [CommRing R] :
    MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R :=
  GroupTheory.commutatorMap

/-- The involution of `R[G]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def finiteMinusOrthogonalGroupAlgebraInvolution (n : ℕ) (K : Type) [Field K] (a : K) (R : Type*) [CommRing R] :
    MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R :=
  GroupTheory.invol

/-- The conjugation action of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def finiteMinusOrthogonalGroupAlgebraConjugationAction (n : ℕ) (K : Type) [Field K] (a : K) (R : Type*) [CommRing R] :
    MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{g⁻¹h⁻¹gh}`. -/
noncomputable def finiteMinusOrthogonalGroupAlgebraGroupCommutator (n : ℕ) (K : Type) [Field K] (a : K) (R : Type*) [CommRing R] :
    MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R →ₗ[R] MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R :=
  SimpleGroupAlgebras.groupCommutatorMap (MinusTypeOrthogonalGroupsOverFiniteFields n K a) R

end Catalogue
