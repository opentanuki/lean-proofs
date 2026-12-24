import Catalogue.AlternatingGroups
import Mathlib.Order.PiLex
import Mathlib.Data.Finset.Sort
import Catalogue.Basic
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! O000545 (Alternating group algebras) and its maps M002000 (Group algebra multiplication for the
alternating groups), M002001 (Group algebra squaring for the alternating groups), M002002 (Group
algebra commutator for the alternating groups), M002003 (Group algebra involution for the
alternating groups), M002004 (Group algebra conjugation action for the alternating groups), M002005
(Group commutator map for the alternating groups).

The group algebra `R[A_n]` is Mathlib's `MonoidAlgebra R G` for the group `G` of record O000501,
with the product `e_g e_h := e_{gh}` extended bilinearly. The basis lists the even permutations in
the lexicographic order of their one-line notations, which needs `n ≥ 2`. The commutator, the
involution, and the conjugation action are the maps `commutatorMap`, `invol`, and `conjAction` of
`OpenTanuki.GroupTheory.GroupAlgebra`, and the group commutator map is
`Catalogue.SimpleGroupAlgebras.groupCommutatorMap`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[A_n]` over a commutative ring `R`: the free `R`-module with basis `e_g` for
the elements `g` of the group `A_n` and the product `e_g e_h := e_{gh}`. -/
abbrev AlternatingGroupAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (AlternatingGroups n)

/-- The one-line notations `(σ(1), …, σ(n))` of the even permutations of `n` letters, in the
lexicographically ordered type `Lex (Fin n → Fin n)`. -/
noncomputable def AlternatingGroupAlgebras.oneLineNotations (n : ℕ) : Finset (Lex (Fin n → Fin n)) :=
  Finset.univ.image fun σ : AlternatingGroups n => toLex ⇑(σ : Equiv.Perm (Fin n))

/-- An even permutation is determined by its one-line notation. -/
theorem AlternatingGroupAlgebras.oneLine_injective (n : ℕ) :
    Function.Injective fun σ : AlternatingGroups n => toLex ⇑(σ : Equiv.Perm (Fin n)) :=
  toLex.injective.comp (DFunLike.coe_injective.comp Subtype.val_injective)

/-- There are `n!/2` one-line notations of even permutations for `n ≥ 2`. -/
theorem AlternatingGroupAlgebras.card_oneLineNotations (n : ℕ) (hn : 2 ≤ n) :
    (AlternatingGroupAlgebras.oneLineNotations n).card = n.factorial / 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [AlternatingGroupAlgebras.oneLineNotations, Finset.card_image_of_injective _ (AlternatingGroupAlgebras.oneLine_injective n),
    Finset.card_univ, card_alternatingGroup, Fintype.card_fin]

/-- The numbering of the even permutations of `n` letters, for `n ≥ 2`, in the lexicographic order of
their one-line notations. -/
noncomputable def AlternatingGroupAlgebras.order (n : ℕ) (hn : 2 ≤ n) : AlternatingGroups n ≃ Fin (n.factorial / 2) :=
  (Equiv.ofBijective (fun σ : AlternatingGroups n =>
      (⟨toLex ⇑(σ : Equiv.Perm (Fin n)), Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩ :
        AlternatingGroupAlgebras.oneLineNotations n))
    ⟨fun σ τ h => AlternatingGroupAlgebras.oneLine_injective n (congrArg Subtype.val h),
      fun ⟨x, hx⟩ => by
        obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨σ, rfl⟩⟩).trans
    ((AlternatingGroupAlgebras.oneLineNotations n).orderIsoOfFin (AlternatingGroupAlgebras.card_oneLineNotations n hn)).symm.toEquiv

/-- The basis `e_σ` of `R[A_n]` for `n ≥ 2`, with the even permutations in the lexicographic order of
their one-line notations. -/
noncomputable def AlternatingGroupAlgebras.basis (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    Basis (Fin (n.factorial / 2)) R (AlternatingGroupAlgebras n R) :=
  (MonoidAlgebra.basis _ R).reindex (AlternatingGroupAlgebras.order n hn)

/-- Group algebra multiplication `(x, y) ↦ xy` in `R[A_n]`, whose coordinates are
`z_h := ∑ g, x_g y_{g⁻¹h}`. -/
noncomputable def alternatingGroupAlgebraMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    AlternatingGroupAlgebras n R →ₗ[R] AlternatingGroupAlgebras n R →ₗ[R] AlternatingGroupAlgebras n R :=
  LinearMap.mul R (AlternatingGroupAlgebras n R)

/-- Squaring `x ↦ x^2` in `R[A_n]`, with the coordinates `z_h := ∑ g, x_g x_{g⁻¹h}`: the coordinates of
`x^2` in the basis of the even permutations in lexicographic order, as polynomials in those of `x`. -/
noncomputable def alternatingGroupAlgebraSquaring (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    Fin (n.factorial / 2) → MvPolynomial (Fin (n.factorial / 2)) R :=
  diagonalPolynomial (AlternatingGroupAlgebras.basis n hn R) (AlternatingGroupAlgebras.basis n hn R) (LinearMap.mul R (AlternatingGroupAlgebras n R))

/-- The commutator `(x, y) ↦ xy - yx` of `R[A_n]`. -/
noncomputable def alternatingGroupAlgebraCommutator (n : ℕ) (R : Type*) [CommRing R] :
    AlternatingGroupAlgebras n R →ₗ[R] AlternatingGroupAlgebras n R →ₗ[R] AlternatingGroupAlgebras n R :=
  GroupTheory.commutatorMap

/-- The involution of `R[A_n]`, the linear map that sends each basis element `e_g` to `e_{g⁻¹}`. -/
noncomputable def alternatingGroupAlgebraInvolution (n : ℕ) (R : Type*) [CommRing R] :
    AlternatingGroupAlgebras n R →ₗ[R] AlternatingGroupAlgebras n R :=
  GroupTheory.invol

/-- The conjugation action of `R[A_n]`, the bilinear map that sends `(e_g, e_h)` to `e_{ghg⁻¹}`. -/
noncomputable def alternatingGroupAlgebraConjugationAction (n : ℕ) (R : Type*) [CommRing R] :
    AlternatingGroupAlgebras n R →ₗ[R] AlternatingGroupAlgebras n R →ₗ[R] AlternatingGroupAlgebras n R :=
  GroupTheory.conjAction

/-- The group commutator map of `R[A_n]`, the bilinear map that sends `(e_g, e_h)` to
`e_{g⁻¹h⁻¹gh}`. -/
noncomputable def alternatingGroupAlgebraGroupCommutator (n : ℕ) (R : Type*) [CommRing R] :
    AlternatingGroupAlgebras n R →ₗ[R] AlternatingGroupAlgebras n R →ₗ[R] AlternatingGroupAlgebras n R :=
  SimpleGroupAlgebras.groupCommutatorMap (AlternatingGroups n) R

end Catalogue
