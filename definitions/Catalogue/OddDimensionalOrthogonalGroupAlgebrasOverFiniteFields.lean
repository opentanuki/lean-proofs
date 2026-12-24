import Catalogue.OddDimensionalOrthogonalGroupsOverFiniteFields
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000773 (Group algebras of the orthogonal groups) and its maps M002472 (Group algebra multiplication), M002473 (Group algebra squaring), M002474 (Group algebra commutator), M002475 (Group algebra involution), M002476 (Group algebra conjugation action), M002477 (Group commutator map).

The group algebra `R[G]` is Mathlib's `MonoidAlgebra R G` for the orthogonal group `O_{2n+1}(K)` of its record, with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of `OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is `Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[G]` of the orthogonal group `O_{2n+1}(K)` over a commutative ring `R`: the free `R`-module with basis `e_g` for the elements `g` of the group and the product `e_g e_h := e_{gh}`. -/
abbrev OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (OddDimensionalOrthogonalGroupsOverFiniteFields n K)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[G]` for the elements of the group listed in the order `e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields.basis (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] {N : ℕ} (e : OddDimensionalOrthogonalGroupsOverFiniteFields n K ≃ Fin N) :
    Basis (Fin N) R (OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[G]`, whose coordinates are `z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def finiteOddOrthogonalGroupAlgebraMultiplication (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] :
    OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R :=
  LinearMap.mul R (OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R)

/-- Squaring `x ↦ x^2` in `R[G]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}` in the basis of the record, as polynomials in those of `x`. -/
noncomputable def finiteOddOrthogonalGroupAlgebraSquaring (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] {N : ℕ} (e : OddDimensionalOrthogonalGroupsOverFiniteFields n K ≃ Fin N) :
    Fin (N) → MvPolynomial (Fin (N)) R :=
  diagonalPolynomial (OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields.basis n K R e) (OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields.basis n K R e) (LinearMap.mul R (OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[G]`. -/
noncomputable def finiteOddOrthogonalGroupAlgebraCommutator (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] :
    OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R :=
  GroupTheory.commutatorMap

/-- The involution of `R[G]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def finiteOddOrthogonalGroupAlgebraInvolution (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] :
    OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R :=
  GroupTheory.invol

/-- The conjugation action of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def finiteOddOrthogonalGroupAlgebraConjugationAction (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] :
    OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{g⁻¹h⁻¹gh}`. -/
noncomputable def finiteOddOrthogonalGroupAlgebraGroupCommutator (n : ℕ) (K : Type) [Field K] (R : Type*) [CommRing R] :
    OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R →ₗ[R] OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R :=
  SimpleGroupAlgebras.groupCommutatorMap (OddDimensionalOrthogonalGroupsOverFiniteFields n K) R

end Catalogue
