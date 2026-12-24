import Catalogue.CoxeterGroupE6
import Catalogue.CoxeterGroupE7
import Catalogue.CoxeterGroupE8
import Catalogue.CoxeterGroupF4
import Catalogue.CoxeterGroupH3
import Catalogue.CoxeterGroupH4
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000767 (Group algebras of the exceptional finite Coxeter groups) and its maps M002436 (Group algebra multiplication), M002437 (Group algebra squaring), M002438 (Group algebra commutator), M002439 (Group algebra involution), M002440 (Group algebra conjugation action), M002441 (Group commutator map).

The group algebra `R[G]` is Mathlib's `MonoidAlgebra R G` for the exceptional finite Coxeter group `W` of its record, with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements of the group in the order of an enumeration `e : G ≃ Fin N`, the fixed order of the record. The commutator, the involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of `OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is `Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The names of the exceptional finite Coxeter groups of the record other than `W(G_2)`. -/
inductive ExceptionalCoxeterGroupAlgebras.Name
  /-- The group `W(E_6)`. -/
  | E6
  /-- The group `W(E_7)`. -/
  | E7
  /-- The group `W(E_8)`. -/
  | E8
  /-- The group `W(F_4)`. -/
  | F4
  /-- The group `W(H_3)`. -/
  | H3
  /-- The group `W(H_4)`. -/
  | H4
  deriving DecidableEq

/-- The group with a given name: the Coxeter group of that record. -/
abbrev ExceptionalCoxeterGroupAlgebras.group : ExceptionalCoxeterGroupAlgebras.Name → Type
  | .E6 => CoxeterGroupE6
  | .E7 => CoxeterGroupE7
  | .E8 => CoxeterGroupE8
  | .F4 => CoxeterGroupF4
  | .H3 => CoxeterGroupH3
  | .H4 => CoxeterGroupH4

/-- Each named group is a group. -/
instance ExceptionalCoxeterGroupAlgebras.instGroup :
    (W : ExceptionalCoxeterGroupAlgebras.Name) → Group (ExceptionalCoxeterGroupAlgebras.group W)
  | .E6 => inferInstanceAs (Group CoxeterGroupE6)
  | .E7 => inferInstanceAs (Group CoxeterGroupE7)
  | .E8 => inferInstanceAs (Group CoxeterGroupE8)
  | .F4 => inferInstanceAs (Group CoxeterGroupF4)
  | .H3 => inferInstanceAs (Group CoxeterGroupH3)
  | .H4 => inferInstanceAs (Group CoxeterGroupH4)


/-- The group algebra `R[G]` of the exceptional finite Coxeter group `W` over a commutative ring `R`: the free `R`-module with basis `e_g` for the elements `g` of the group and the product `e_g e_h := e_{gh}`. -/
abbrev ExceptionalCoxeterGroupAlgebras (W : ExceptionalCoxeterGroupAlgebras.Name) (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (ExceptionalCoxeterGroupAlgebras.group W)

/-- The basis `e_{g_0}, …, e_{g_{N-1}}` of `R[G]` for the elements of the group listed in the order `e : G ≃ Fin N`, so that `e_g` has the index `e g`. -/
noncomputable def ExceptionalCoxeterGroupAlgebras.basis (W : ExceptionalCoxeterGroupAlgebras.Name) (R : Type*) [CommRing R] {N : ℕ} (e : ExceptionalCoxeterGroupAlgebras.group W ≃ Fin N) :
    Basis (Fin N) R (ExceptionalCoxeterGroupAlgebras W R) :=
  (MonoidAlgebra.basis _ R).reindex e

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[G]`, whose coordinates are `z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def exceptionalCoxeterGroupAlgebraMultiplication (W : ExceptionalCoxeterGroupAlgebras.Name) (R : Type*) [CommRing R] :
    ExceptionalCoxeterGroupAlgebras W R →ₗ[R] ExceptionalCoxeterGroupAlgebras W R →ₗ[R] ExceptionalCoxeterGroupAlgebras W R :=
  LinearMap.mul R (ExceptionalCoxeterGroupAlgebras W R)

/-- Squaring `x ↦ x^2` in `R[G]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}` in the basis of the record, as polynomials in those of `x`. -/
noncomputable def exceptionalCoxeterGroupAlgebraSquaring (W : ExceptionalCoxeterGroupAlgebras.Name) (R : Type*) [CommRing R] {N : ℕ} (e : ExceptionalCoxeterGroupAlgebras.group W ≃ Fin N) :
    Fin (N) → MvPolynomial (Fin (N)) R :=
  diagonalPolynomial (ExceptionalCoxeterGroupAlgebras.basis W R e) (ExceptionalCoxeterGroupAlgebras.basis W R e) (LinearMap.mul R (ExceptionalCoxeterGroupAlgebras W R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[G]`. -/
noncomputable def exceptionalCoxeterGroupAlgebraCommutator (W : ExceptionalCoxeterGroupAlgebras.Name) (R : Type*) [CommRing R] :
    ExceptionalCoxeterGroupAlgebras W R →ₗ[R] ExceptionalCoxeterGroupAlgebras W R →ₗ[R] ExceptionalCoxeterGroupAlgebras W R :=
  GroupTheory.commutatorMap

/-- The involution of `R[G]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def exceptionalCoxeterGroupAlgebraInvolution (W : ExceptionalCoxeterGroupAlgebras.Name) (R : Type*) [CommRing R] :
    ExceptionalCoxeterGroupAlgebras W R →ₗ[R] ExceptionalCoxeterGroupAlgebras W R :=
  GroupTheory.invol

/-- The conjugation action of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def exceptionalCoxeterGroupAlgebraConjugationAction (W : ExceptionalCoxeterGroupAlgebras.Name) (R : Type*) [CommRing R] :
    ExceptionalCoxeterGroupAlgebras W R →ₗ[R] ExceptionalCoxeterGroupAlgebras W R →ₗ[R] ExceptionalCoxeterGroupAlgebras W R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{g⁻¹h⁻¹gh}`. -/
noncomputable def exceptionalCoxeterGroupAlgebraGroupCommutator (W : ExceptionalCoxeterGroupAlgebras.Name) (R : Type*) [CommRing R] :
    ExceptionalCoxeterGroupAlgebras W R →ₗ[R] ExceptionalCoxeterGroupAlgebras W R →ₗ[R] ExceptionalCoxeterGroupAlgebras W R :=
  SimpleGroupAlgebras.groupCommutatorMap (ExceptionalCoxeterGroupAlgebras.group W) R

end Catalogue
