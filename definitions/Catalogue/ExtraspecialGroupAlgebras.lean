import Catalogue.ExtraspecialGroups
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra
import OpenTanuki.Tensor.PowerIndex

/-! O000763 (Group algebras of the extraspecial groups) and its maps M002412 (Group algebra multiplication), M002413 (Group algebra squaring), M002414 (Group algebra commutator), M002415 (Group algebra involution), M002416 (Group algebra conjugation action), M002417 (Group commutator map).

The group algebra `R[G]` is Mathlib's `MonoidAlgebra R G` for the extraspecial group `p^{1+2n}_±` of its record, with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the triples `(a, b, c)` in the lexicographic order of `(a_1, …, a_n, b_1, …, b_n, c)` with entries `0, …, p - 1`. The commutator, the involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of `OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is `Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[G]` of the extraspecial group `p^{1+2n}_±` over a commutative ring `R`: the free `R`-module with basis `e_g` for the elements `g` of the group and the product `e_g e_h := e_{gh}`. -/
abbrev ExtraspecialGroupAlgebras (p n : ℕ) (minus : Bool) [NeZero p] (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (ExtraspecialGroups p n minus)

/-- The numbering of the triples `(a, b, c)` in the lexicographic order of `(a_1, …, a_n, b_1, …, b_n, c)` with entries `0, …, p - 1`. -/
def ExtraspecialGroupAlgebras.order (p n : ℕ) (minus : Bool) [NeZero p] :
    ExtraspecialGroups p n minus ≃ Fin (p ^ (2 * n + 1)) :=
  ExtraspecialGroups.equivProd.trans <| (Equiv.prodAssoc _ _ _).symm.trans <|
    (((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      (finSumFinEquiv.arrowCongr (Equiv.refl _))).prodCongr (Equiv.funUnique (Fin 1) _).symm).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans <|
    (finSumFinEquiv.trans (finCongr (by ring))).arrowCongr (ZMod.finEquiv p).symm.toEquiv |>.trans
      (OpenTanuki.Tensor.powerIndex p (2 * n + 1)).symm

/-- The basis `e_g` of `R[G]` in the numbering `ExtraspecialGroupAlgebras.order`. -/
noncomputable def ExtraspecialGroupAlgebras.basis (p n : ℕ) (minus : Bool) [NeZero p] (R : Type*) [CommRing R] :
    Basis (Fin (p ^ (2 * n + 1))) R (ExtraspecialGroupAlgebras p n minus R) :=
  (MonoidAlgebra.basis _ R).reindex (ExtraspecialGroupAlgebras.order p n minus)

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[G]`, whose coordinates are `z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def extraspecialPGroupAlgebraMultiplication (p n : ℕ) (minus : Bool) [NeZero p] (R : Type*) [CommRing R] :
    ExtraspecialGroupAlgebras p n minus R →ₗ[R] ExtraspecialGroupAlgebras p n minus R →ₗ[R] ExtraspecialGroupAlgebras p n minus R :=
  LinearMap.mul R (ExtraspecialGroupAlgebras p n minus R)

/-- Squaring `x ↦ x^2` in `R[G]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}` in the basis of the record, as polynomials in those of `x`. -/
noncomputable def extraspecialPGroupAlgebraSquaring (p n : ℕ) (minus : Bool) [NeZero p] (R : Type*) [CommRing R] :
    Fin (p ^ (2 * n + 1)) → MvPolynomial (Fin (p ^ (2 * n + 1))) R :=
  diagonalPolynomial (ExtraspecialGroupAlgebras.basis p n minus R) (ExtraspecialGroupAlgebras.basis p n minus R) (LinearMap.mul R (ExtraspecialGroupAlgebras p n minus R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[G]`. -/
noncomputable def extraspecialPGroupAlgebraCommutator (p n : ℕ) (minus : Bool) [NeZero p] (R : Type*) [CommRing R] :
    ExtraspecialGroupAlgebras p n minus R →ₗ[R] ExtraspecialGroupAlgebras p n minus R →ₗ[R] ExtraspecialGroupAlgebras p n minus R :=
  GroupTheory.commutatorMap

/-- The involution of `R[G]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def extraspecialPGroupAlgebraInvolution (p n : ℕ) (minus : Bool) [NeZero p] (R : Type*) [CommRing R] :
    ExtraspecialGroupAlgebras p n minus R →ₗ[R] ExtraspecialGroupAlgebras p n minus R :=
  GroupTheory.invol

/-- The conjugation action of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def extraspecialPGroupAlgebraConjugationAction (p n : ℕ) (minus : Bool) [NeZero p] (R : Type*) [CommRing R] :
    ExtraspecialGroupAlgebras p n minus R →ₗ[R] ExtraspecialGroupAlgebras p n minus R →ₗ[R] ExtraspecialGroupAlgebras p n minus R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[G]`, the bilinear map that sends `(e_g, e_h)` to `e_{g⁻¹h⁻¹gh}`. -/
noncomputable def extraspecialPGroupAlgebraGroupCommutator (p n : ℕ) (minus : Bool) [NeZero p] (R : Type*) [CommRing R] :
    ExtraspecialGroupAlgebras p n minus R →ₗ[R] ExtraspecialGroupAlgebras p n minus R →ₗ[R] ExtraspecialGroupAlgebras p n minus R :=
  SimpleGroupAlgebras.groupCommutatorMap (ExtraspecialGroups p n minus) R

end Catalogue
