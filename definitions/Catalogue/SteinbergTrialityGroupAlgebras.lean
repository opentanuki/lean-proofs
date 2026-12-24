import Catalogue.SteinbergTrialityGroups
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000558 (Steinberg triality group algebras) and its maps M002078 (Group algebra multiplication for
the Steinberg triality groups), M002079 (Group algebra squaring for the Steinberg triality groups),
M002080 (Group algebra commutator for the Steinberg triality groups), M002081 (Group algebra
involution for the Steinberg triality groups), M002082 (Group algebra conjugation action for the
Steinberg triality groups), M002083 (Group commutator map for the Steinberg triality groups).

The group algebra `R[³D_4(q³)]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record
O000514, with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of
the group in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The
commutator, the involution, and the conjugation action are the maps `commutatorMap`, `invol`, and
`conjAction` of `OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[³D_4(q³)]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `³D_4(q³)` and the product `e_g e_h := e_{gh}`. -/
abbrev SteinbergTrialityGroupAlgebras (p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (SteinbergTrialityGroups p f)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[³D_4(q³)]` for the elements of the group listed in the order
`e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def SteinbergTrialityGroupAlgebras.basis (p f : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] {N : ℕ}
    (e : SteinbergTrialityGroups p f ≃ Fin N) : Basis (Fin N) R (SteinbergTrialityGroupAlgebras p f R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[³D_4(q³)]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def steinbergTrialityGroupAlgebraMultiplication (p f : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] :
    SteinbergTrialityGroupAlgebras p f R →ₗ[R] SteinbergTrialityGroupAlgebras p f R →ₗ[R] SteinbergTrialityGroupAlgebras p f R :=
  LinearMap.mul R (SteinbergTrialityGroupAlgebras p f R)

/-- Squaring `x ↦ x^2` in `R[³D_4(q³)]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis listed by `e`, as polynomials in those of `x`. -/
noncomputable def steinbergTrialityGroupAlgebraSquaring (p f : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] {N : ℕ} (e : SteinbergTrialityGroups p f ≃ Fin N) :
    Fin N → MvPolynomial (Fin N) R :=
  diagonalPolynomial (SteinbergTrialityGroupAlgebras.basis p f R e) (SteinbergTrialityGroupAlgebras.basis p f R e) (LinearMap.mul R (SteinbergTrialityGroupAlgebras p f R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[³D_4(q³)]`. -/
noncomputable def steinbergTrialityGroupAlgebraCommutator (p f : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] :
    SteinbergTrialityGroupAlgebras p f R →ₗ[R] SteinbergTrialityGroupAlgebras p f R →ₗ[R] SteinbergTrialityGroupAlgebras p f R :=
  GroupTheory.commutatorMap

/-- The involution of `R[³D_4(q³)]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def steinbergTrialityGroupAlgebraInvolution (p f : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] :
    SteinbergTrialityGroupAlgebras p f R →ₗ[R] SteinbergTrialityGroupAlgebras p f R :=
  GroupTheory.invol

/-- The conjugation action of `R[³D_4(q³)]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def steinbergTrialityGroupAlgebraConjugationAction (p f : ℕ) [Fact p.Prime] (R :
    Type*) [CommRing R] :
    SteinbergTrialityGroupAlgebras p f R →ₗ[R] SteinbergTrialityGroupAlgebras p f R →ₗ[R] SteinbergTrialityGroupAlgebras p f R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[³D_4(q³)]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def steinbergTrialityGroupAlgebraGroupCommutator (p f : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] :
    SteinbergTrialityGroupAlgebras p f R →ₗ[R] SteinbergTrialityGroupAlgebras p f R →ₗ[R] SteinbergTrialityGroupAlgebras p f R :=
  SimpleGroupAlgebras.groupCommutatorMap (SteinbergTrialityGroups p f) R

end Catalogue
