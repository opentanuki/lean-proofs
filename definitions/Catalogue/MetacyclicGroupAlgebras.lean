import Catalogue.MetacyclicGroups
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000762 (Group algebras of the metacyclic groups) and its maps M002406 (Group algebra multiplication), M002407 (Group algebra squaring), M002408 (Group algebra commutator), M002409 (Group algebra involution), M002410 (Group algebra conjugation action), M002411 (Group commutator map).

The group algebra `R[G]` is Mathlib's `MonoidAlgebra R G` for the metacyclic group `⟨a, b | a^m = 1, b^n = a^t, b a b⁻¹ = a^r⟩` of its record, with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the elements `a^i b^j` with `a^i b^j` at the position `i + m j`, counting from `0`. The commutator, the involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of `OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is `Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[G]` of the metacyclic group `⟨a, b | a^m = 1, b^n = a^t, b a b⁻¹ = a^r⟩` over a commutative ring `R`: the free `R`-module with basis `e_g` for the elements `g` of the group and the product `e_g e_h := e_{gh}`. -/
abbrev MetacyclicGroupAlgebras (m n r t : ℕ) [NeZero m] [NeZero n] [Fact ((r : ZMod m) ^ n = 1)] [Fact ((t : ZMod m) * r = t)] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (MetacyclicGroups m n r t)

/-- The numbering of the elements `a^i b^j` of the metacyclic group, with `a^i b^j` at the position `i + m j`. -/
def MetacyclicGroupAlgebras.order (m n r t : ℕ) [NeZero m] : MetacyclicGroups m n r t ≃ Fin (m * n) :=
  MetacyclicGroups.equivProd.trans <| ((ZMod.finEquiv m).symm.toEquiv.prodCongr (Equiv.refl _)).trans <|
    (Equiv.prodComm _ _).trans <| finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))

/-- The basis `e_g` of `R[G]` in the numbering `MetacyclicGroupAlgebras.order`. -/
noncomputable def MetacyclicGroupAlgebras.basis (m n r t : ℕ) [NeZero m] [NeZero n] [Fact ((r : ZMod m) ^ n = 1)] [Fact ((t : ZMod m) * r = t)] (R : Type*) [CommRing R] :
    Basis (Fin (m * n)) R (MetacyclicGroupAlgebras m n r t R) :=
  (MonoidAlgebra.basis _ R).reindex (MetacyclicGroupAlgebras.order m n r t)

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[G]`, whose coordinates are `z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def metacyclicGroupAlgebraMultiplication (m n r t : ℕ) [NeZero m] [NeZero n] [Fact ((r : ZMod m) ^ n = 1)] [Fact ((t : ZMod m) * r = t)] (R : Type*) [CommRing R] :
    MetacyclicGroupAlgebras m n r t R →ₗ[R] MetacyclicGroupAlgebras m n r t R →ₗ[R] MetacyclicGroupAlgebras m n r t R :=
  LinearMap.mul R (MetacyclicGroupAlgebras m n r t R)

/-- Squaring `x ↦ x^2` in `R[G]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}` in the basis of the record, as polynomials in those of `x`. -/
noncomputable def metacyclicGroupAlgebraSquaring (m n r t : ℕ) [NeZero m] [NeZero n] [Fact ((r : ZMod m) ^ n = 1)] [Fact ((t : ZMod m) * r = t)] (R : Type*) [CommRing R] :
    Fin (m * n) → MvPolynomial (Fin (m * n)) R :=
  diagonalPolynomial (MetacyclicGroupAlgebras.basis m n r t R) (MetacyclicGroupAlgebras.basis m n r t R) (LinearMap.mul R (MetacyclicGroupAlgebras m n r t R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[G]`. -/
noncomputable def metacyclicGroupAlgebraCommutator (m n r t : ℕ) [NeZero m] [NeZero n] [Fact ((r : ZMod m) ^ n = 1)] [Fact ((t : ZMod m) * r = t)] (R : Type*) [CommRing R] :
    MetacyclicGroupAlgebras m n r t R →ₗ[R] MetacyclicGroupAlgebras m n r t R →ₗ[R] MetacyclicGroupAlgebras m n r t R :=
  GroupTheory.commutatorMap

/-- The involution of `R[G]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def metacyclicGroupAlgebraInvolution (m n r t : ℕ) [NeZero m] [NeZero n] [Fact ((r : ZMod m) ^ n = 1)] [Fact ((t : ZMod m) * r = t)] (R : Type*) [CommRing R] :
    MetacyclicGroupAlgebras m n r t R →ₗ[R] MetacyclicGroupAlgebras m n r t R :=
  GroupTheory.invol

/-- The conjugation action of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def metacyclicGroupAlgebraConjugationAction (m n r t : ℕ) [NeZero m] [NeZero n] [Fact ((r : ZMod m) ^ n = 1)] [Fact ((t : ZMod m) * r = t)] (R : Type*) [CommRing R] :
    MetacyclicGroupAlgebras m n r t R →ₗ[R] MetacyclicGroupAlgebras m n r t R →ₗ[R] MetacyclicGroupAlgebras m n r t R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{g⁻¹h⁻¹gh}`. -/
noncomputable def metacyclicGroupAlgebraGroupCommutator (m n r t : ℕ) [NeZero m] [NeZero n] [Fact ((r : ZMod m) ^ n = 1)] [Fact ((t : ZMod m) * r = t)] (R : Type*) [CommRing R] :
    MetacyclicGroupAlgebras m n r t R →ₗ[R] MetacyclicGroupAlgebras m n r t R →ₗ[R] MetacyclicGroupAlgebras m n r t R :=
  SimpleGroupAlgebras.groupCommutatorMap (MetacyclicGroups m n r t) R

end Catalogue
