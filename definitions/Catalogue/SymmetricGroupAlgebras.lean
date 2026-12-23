import Catalogue.GroupAlgebras
import Mathlib.Order.PiLex
import Mathlib.Data.Finset.Sort

/-! The group algebras of the symmetric groups and their maps: O000357 (Symmetric group
algebras), M001278 (Symmetric group algebra multiplication), and M001279 (Symmetric group Fourier
transform).

The symmetric group `S_n` is Mathlib's `Equiv.Perm (Fin n)`, whose product `σ * τ` applies `τ`
first, and `R[S_n]` is Mathlib's `MonoidAlgebra`. The permutations are listed in the
lexicographic order of their one-line notations `(σ(1), …, σ(n))`: the one-line notations form a
finite subset of `Lex (Fin n → Fin n)`, and the permutation of index `t` is the one whose
one-line notation is the element of rank `t` of this subset. The Fourier transform is the group
algebra Fourier transform of O000124 for the group `S_n`. -/

namespace Catalogue

open OpenTanuki Module

/-- The group algebra `R[S_n]` of the symmetric group on `n` letters over a commutative ring `R`:
the free `R`-module with basis `e_σ` for `σ ∈ S_n` and product `e_σ e_τ := e_{στ}`. The definition
also accepts `n = 0`, which the record excludes, and agrees with the record for `n ≥ 1`. -/
abbrev SymmetricGroupAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (Equiv.Perm (Fin n))

/-- The one-line notations `(σ(1), …, σ(n))` of the permutations of `n` letters, in the
lexicographically ordered type `Lex (Fin n → Fin n)`. -/
noncomputable def SymmetricGroupAlgebras.oneLineNotations (n : ℕ) : Finset (Lex (Fin n → Fin n)) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin n) => toLex ⇑σ

/-- A permutation is determined by its one-line notation. -/
theorem SymmetricGroupAlgebras.oneLine_injective (n : ℕ) :
    Function.Injective fun σ : Equiv.Perm (Fin n) => toLex ⇑σ :=
  toLex.injective.comp DFunLike.coe_injective

/-- There are `n!` one-line notations. -/
theorem SymmetricGroupAlgebras.card_oneLineNotations (n : ℕ) :
    (SymmetricGroupAlgebras.oneLineNotations n).card = n.factorial := by
  rw [SymmetricGroupAlgebras.oneLineNotations,
    Finset.card_image_of_injective _ (SymmetricGroupAlgebras.oneLine_injective n), Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

/-- The numbering of the permutations of `n` letters in the lexicographic order of their one-line
notations. -/
noncomputable def SymmetricGroupAlgebras.order (n : ℕ) : Equiv.Perm (Fin n) ≃ Fin n.factorial :=
  (Equiv.ofBijective (fun σ : Equiv.Perm (Fin n) => (⟨toLex ⇑σ, Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩ :
      SymmetricGroupAlgebras.oneLineNotations n))
    ⟨fun σ τ h => SymmetricGroupAlgebras.oneLine_injective n (congrArg Subtype.val h),
      fun ⟨x, hx⟩ => by
        obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨σ, rfl⟩⟩).trans
    ((SymmetricGroupAlgebras.oneLineNotations n).orderIsoOfFin
      (SymmetricGroupAlgebras.card_oneLineNotations n)).symm.toEquiv

/-- The one-line notation of the permutation of index `t` is the element of rank `t` of the
one-line notations in lexicographic order. -/
theorem SymmetricGroupAlgebras.order_symm_apply (n : ℕ) (t : Fin n.factorial) :
    toLex ⇑((SymmetricGroupAlgebras.order n).symm t) =
      (SymmetricGroupAlgebras.oneLineNotations n).orderEmbOfFin
        (SymmetricGroupAlgebras.card_oneLineNotations n) t := by
  obtain ⟨σ, rfl⟩ := (SymmetricGroupAlgebras.order n).surjective t
  rw [Equiv.symm_apply_apply, ← Finset.coe_orderIsoOfFin_apply]
  simp only [SymmetricGroupAlgebras.order, Equiv.trans_apply]
  exact (congrArg Subtype.val (OrderIso.apply_symm_apply
    ((SymmetricGroupAlgebras.oneLineNotations n).orderIsoOfFin
      (SymmetricGroupAlgebras.card_oneLineNotations n))
    ⟨toLex ⇑σ, Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩)).symm

/-- The basis `e_σ` of `R[S_n]`, with the permutations in the lexicographic order of their
one-line notations. -/
noncomputable def SymmetricGroupAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin n.factorial) R (SymmetricGroupAlgebras n R) :=
  (MonoidAlgebra.basis _ R).reindex (SymmetricGroupAlgebras.order n)

/-- The basis element of index `t` is `e_σ` for the permutation `σ` of index `t`. -/
theorem SymmetricGroupAlgebras.basis_apply (n : ℕ) (R : Type*) [CommRing R] (t : Fin n.factorial) :
    SymmetricGroupAlgebras.basis n R t =
      MonoidAlgebra.single ((SymmetricGroupAlgebras.order n).symm t) 1 :=
  reindexBasis_apply _ t

/-- Symmetric group algebra multiplication `(x, y) ↦ xy`, whose coordinates are
`z_π := ∑ σ, x_σ y_{σ⁻¹π}`. The definition also accepts `n = 0`, which the record excludes, and
agrees with the record for `n ≥ 1`. -/
noncomputable def symmetricGroupAlgebraMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    SymmetricGroupAlgebras n R →ₗ[R] SymmetricGroupAlgebras n R →ₗ[R] SymmetricGroupAlgebras n R :=
  LinearMap.mul R (SymmetricGroupAlgebras n R)

/-- The Fourier transform `x ↦ (ρ_1(x), …, ρ_k(x))` of `F[S_n]` over a field `F` for matrix
representations `ρ_l` of degrees `f^{λ_l}`, with `ρ_l(x) := ∑ σ, x_σ ρ_l(σ)`: the group algebra
Fourier transform of `S_n`. The record takes a field of characteristic `0` or greater than `n` and
the irreducible representations of the partitions `λ_1, …, λ_k` of `n`; the definition applies to
every family of representations and agrees with the record under these conditions. It also
accepts `n = 0`, which the record excludes. -/
noncomputable def symmetricGroupFourierTransform (n : ℕ) (F : Type*) [Field F] (k : ℕ)
    (sizes : Fin k → ℕ) (ρ : (l : Fin k) → Equiv.Perm (Fin n) →* Matrix (Fin (sizes l)) (Fin (sizes l)) F) :
    SymmetricGroupAlgebras n F →ₗ[F] ((l : Fin k) → Matrix (Fin (sizes l)) (Fin (sizes l)) F) :=
  groupAlgebraFourierTransform (Equiv.Perm (Fin n)) F k sizes ρ

end Catalogue
