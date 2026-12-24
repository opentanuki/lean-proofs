import Catalogue.SteinbergGroups2E6
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000557 (Group algebras of the Steinberg groups of type 2E6) and its maps M002072 (Group algebra
multiplication for the Steinberg groups of type 2E6), M002073 (Group algebra squaring for the
Steinberg groups of type 2E6), M002074 (Group algebra commutator for the Steinberg groups of type
2E6), M002075 (Group algebra involution for the Steinberg groups of type 2E6), M002076 (Group
algebra conjugation action for the Steinberg groups of type 2E6), M002077 (Group commutator map for
the Steinberg groups of type 2E6).

The group algebra `R[²E_6(q²)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record
O000513, with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of
the group in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The
commutator, the involution, and the conjugation action are the maps `commutatorMap`, `invol`, and
`conjAction` of `OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[²E_6(q²)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `²E_6(q²)` and the product `e_g e_h := e_{gh}`. -/
abbrev SteinbergGroupAlgebras2E6 (p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (SteinbergGroups2E6 p f)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[²E_6(q²)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def SteinbergGroupAlgebras2E6.basis (p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    {N : ℕ}
    (e : SteinbergGroups2E6 p f ≃ Fin N) : Basis (Fin N) R (SteinbergGroupAlgebras2E6 p f R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[²E_6(q²)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def steinbergGroupAlgebra2e6Multiplication (p f : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] :
    SteinbergGroupAlgebras2E6 p f R →ₗ[R] SteinbergGroupAlgebras2E6 p f R →ₗ[R] SteinbergGroupAlgebras2E6 p f R :=
  LinearMap.mul R (SteinbergGroupAlgebras2E6 p f R)

/-- Squaring `x ↦ x^2` in `R[²E_6(q²)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def steinbergGroupAlgebra2e6Squaring (p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    {N : ℕ} (e : SteinbergGroups2E6 p f ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (SteinbergGroupAlgebras2E6.basis p f R e) (SteinbergGroupAlgebras2E6.basis p f R e) (LinearMap.mul R (SteinbergGroupAlgebras2E6 p f R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[²E_6(q²)]`. -/
noncomputable def steinbergGroupAlgebra2e6Commutator (p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing
    R] :
    SteinbergGroupAlgebras2E6 p f R →ₗ[R] SteinbergGroupAlgebras2E6 p f R →ₗ[R] SteinbergGroupAlgebras2E6 p f R :=
  GroupTheory.commutatorMap

/-- The involution of `R[²E_6(q²)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def steinbergGroupAlgebra2e6Involution (p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing
    R] :
    SteinbergGroupAlgebras2E6 p f R →ₗ[R] SteinbergGroupAlgebras2E6 p f R :=
  GroupTheory.invol

/-- The conjugation action of `R[²E_6(q²)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def steinbergGroupAlgebra2e6ConjugationAction (p f : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] :
    SteinbergGroupAlgebras2E6 p f R →ₗ[R] SteinbergGroupAlgebras2E6 p f R →ₗ[R] SteinbergGroupAlgebras2E6 p f R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[²E_6(q²)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def steinbergGroupAlgebra2e6GroupCommutator (p f : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] :
    SteinbergGroupAlgebras2E6 p f R →ₗ[R] SteinbergGroupAlgebras2E6 p f R →ₗ[R] SteinbergGroupAlgebras2E6 p f R :=
  SimpleGroupAlgebras.groupCommutatorMap (SteinbergGroups2E6 p f) R

end Catalogue
