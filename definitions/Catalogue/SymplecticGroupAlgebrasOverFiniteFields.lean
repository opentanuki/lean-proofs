import Catalogue.SymplecticGroupsOverFiniteFields
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000772 (Group algebras of the symplectic groups) and its maps M002466 (Group algebra multiplication), M002467 (Group algebra squaring), M002468 (Group algebra commutator), M002469 (Group algebra involution), M002470 (Group algebra conjugation action), M002471 (Group commutator map).

The group algebra `R[G]` is Mathlib's `MonoidAlgebra R G` for the symplectic group `Sp_{2n}(K)` of its record, with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of `OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is `Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[G]` of the symplectic group `Sp_{2n}(K)` over a commutative ring `R`: the free `R`-module with basis `e_g` for the elements `g` of the group and the product `e_g e_h := e_{gh}`. -/
abbrev SymplecticGroupAlgebrasOverFiniteFields (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (SymplecticGroupsOverFiniteFields n K)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[G]` for the elements of the group listed in the order `e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def SymplecticGroupAlgebrasOverFiniteFields.basis (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] {N : ℕ} (e : SymplecticGroupsOverFiniteFields n K ≃ Fin N) :
    Basis (Fin N) R (SymplecticGroupAlgebrasOverFiniteFields n K R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[G]`, whose coordinates are `z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def finiteSymplecticGroupAlgebraMultiplication (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] :
    SymplecticGroupAlgebrasOverFiniteFields n K R →ₗ[R] SymplecticGroupAlgebrasOverFiniteFields n K R →ₗ[R] SymplecticGroupAlgebrasOverFiniteFields n K R :=
  LinearMap.mul R (SymplecticGroupAlgebrasOverFiniteFields n K R)

/-- Squaring `x ↦ x^2` in `R[G]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}` in the basis of the record, as polynomials in those of `x`. -/
noncomputable def finiteSymplecticGroupAlgebraSquaring (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] {N : ℕ} (e : SymplecticGroupsOverFiniteFields n K ≃ Fin N) :
    Fin (N) → MvPolynomial (Fin (N)) R :=
  diagonalPolynomial (SymplecticGroupAlgebrasOverFiniteFields.basis n K R e) (SymplecticGroupAlgebrasOverFiniteFields.basis n K R e) (LinearMap.mul R (SymplecticGroupAlgebrasOverFiniteFields n K R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[G]`. -/
noncomputable def finiteSymplecticGroupAlgebraCommutator (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] :
    SymplecticGroupAlgebrasOverFiniteFields n K R →ₗ[R] SymplecticGroupAlgebrasOverFiniteFields n K R →ₗ[R] SymplecticGroupAlgebrasOverFiniteFields n K R :=
  GroupTheory.commutatorMap

/-- The involution of `R[G]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def finiteSymplecticGroupAlgebraInvolution (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] :
    SymplecticGroupAlgebrasOverFiniteFields n K R →ₗ[R] SymplecticGroupAlgebrasOverFiniteFields n K R :=
  GroupTheory.invol

/-- The conjugation action of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def finiteSymplecticGroupAlgebraConjugationAction (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] :
    SymplecticGroupAlgebrasOverFiniteFields n K R →ₗ[R] SymplecticGroupAlgebrasOverFiniteFields n K R →ₗ[R] SymplecticGroupAlgebrasOverFiniteFields n K R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{g⁻¹h⁻¹gh}`. -/
noncomputable def finiteSymplecticGroupAlgebraGroupCommutator (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] :
    SymplecticGroupAlgebrasOverFiniteFields n K R →ₗ[R] SymplecticGroupAlgebrasOverFiniteFields n K R →ₗ[R] SymplecticGroupAlgebrasOverFiniteFields n K R :=
  SimpleGroupAlgebras.groupCommutatorMap (SymplecticGroupsOverFiniteFields n K) R

end Catalogue
