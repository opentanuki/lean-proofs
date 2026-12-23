import Catalogue.SymmetricGroupAlgebras
import Mathlib.GroupTheory.SemidirectProduct

/-! The group algebras of the wreath products `G ≀ S_n` and their maps: O000360 (Group algebras of
wreath products), M001283 (Wreath product group algebra multiplication), and M001284 (Wreath
product Fourier transform).

The wreath product `G ≀ S_n` is the semidirect product `G^n ⋊ S_n` of Mathlib, for the action
`(σ · h)_i := h_{σ⁻¹(i)}` of `S_n` on `G^n` given by `mulAutArrow`, so that
`(g; σ)(h; τ) = (g (σ · h); στ)`, and `R[G ≀ S_n]` is Mathlib's `MonoidAlgebra`. Its elements are
listed lexicographically in `(g_1, …, g_n, σ)` for an order `e : G ≃ Fin m` of `G` and the
lexicographic order of the one-line notations of O000357 for `S_n`. The Fourier transform is
the group algebra Fourier transform of O000124 for the group `G ≀ S_n`. -/

namespace Catalogue

open OpenTanuki Module

/-- The wreath product `G ≀ S_n := G^n ⋊ S_n` of a group `G` by the symmetric group on `n`
letters, with the product `(g; σ)(h; τ) := (g_1 h_{σ⁻¹(1)}, …, g_n h_{σ⁻¹(n)}; στ)`. -/
abbrev WreathProduct (G : Type*) [Group G] (n : ℕ) : Type _ :=
  (Fin n → G) ⋊[mulAutArrow] Equiv.Perm (Fin n)

/-- The wreath product of a finite group is finite. -/
instance (G : Type*) [Group G] [Fintype G] (n : ℕ) : Fintype (WreathProduct G n) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- Equality in the wreath product is decided on the pairs `(g, σ)`. -/
instance (G : Type*) [Group G] [DecidableEq G] (n : ℕ) :
    DecidableEq (WreathProduct G n) := fun x y =>
  decidable_of_iff (SemidirectProduct.equivProd x = SemidirectProduct.equivProd y)
    SemidirectProduct.equivProd.injective.eq_iff

/-- The group algebra `R[G ≀ S_n]` of the wreath product of a finite group `G` by `S_n` over a
commutative ring `R`: the free `R`-module with basis `e_w` for `w ∈ G ≀ S_n` and product
`e_v e_w := e_{vw}`. The definition also accepts `n = 0`, which the record excludes, and agrees with
the record for `n ≥ 1`. -/
abbrev WreathProductGroupAlgebras (G : Type*) [Group G] [Fintype G] (n : ℕ)
    (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (WreathProduct G n)

/-- The numbering of the elements `(g_1, …, g_n; σ)` of `G ≀ S_n` in lexicographic order, for the
order `e : G ≃ Fin m` of `G` and the lexicographic order of the permutations: the element has the
number `(∑ i, e(g_i) m^{n-i}) n! + (number of σ)`. -/
noncomputable def WreathProductGroupAlgebras.order (G : Type*) [Group G] (n : ℕ) {m : ℕ}
    (e : G ≃ Fin m) : WreathProduct G n ≃ Fin (m ^ n * n.factorial) :=
  SemidirectProduct.equivProd.trans <|
    (((Equiv.arrowCongr (Equiv.refl (Fin n)) e).trans (Tensor.powerIndex m n).symm).prodCongr
      (SymmetricGroupAlgebras.order n)).trans finProdFinEquiv

/-- The number of `(g; σ)` is `(∑ i, e(g_i) m^{n-i}) n!` plus the number of `σ`. -/
theorem WreathProductGroupAlgebras.order_apply (G : Type*) [Group G] (n : ℕ) {m : ℕ}
    (e : G ≃ Fin m) (w : WreathProduct G n) :
    (WreathProductGroupAlgebras.order G n e w : ℕ) =
      SymmetricGroupAlgebras.order n w.right +
        n.factorial * (Tensor.powerIndex m n).symm (fun i => e (w.left i)) := rfl

/-- The basis `e_w` of `R[G ≀ S_n]`, with the elements `w = (g_1, …, g_n; σ)` in lexicographic
order for the order `e` of `G`. -/
noncomputable def WreathProductGroupAlgebras.basis (G : Type*) [Group G] [Fintype G] (n : ℕ) (R : Type*) [CommRing R] {m : ℕ} (e : G ≃ Fin m) :
    Basis (Fin (m ^ n * n.factorial)) R (WreathProductGroupAlgebras G n R) :=
  (MonoidAlgebra.basis _ R).reindex (WreathProductGroupAlgebras.order G n e)

/-- The basis element of index `t` is `e_w` for the element `w` with number `t`. -/
theorem WreathProductGroupAlgebras.basis_apply (G : Type*) [Group G] [Fintype G] (n : ℕ) (R : Type*) [CommRing R] {m : ℕ} (e : G ≃ Fin m) (t : Fin (m ^ n * n.factorial)) :
    WreathProductGroupAlgebras.basis G n R e t =
      MonoidAlgebra.single ((WreathProductGroupAlgebras.order G n e).symm t) 1 :=
  reindexBasis_apply _ t

/-- Wreath product group algebra multiplication `(x, y) ↦ xy`, whose coordinates are
`z_w := ∑ v, x_v y_{v⁻¹w}`. The definition also accepts `n = 0`, which the record excludes, and
agrees with the record for `n ≥ 1`. -/
noncomputable def wreathProductGroupAlgebraMultiplication (G : Type*) [Group G] [Fintype G] (n : ℕ) (R : Type*) [CommRing R] :
    WreathProductGroupAlgebras G n R →ₗ[R] WreathProductGroupAlgebras G n R →ₗ[R]
      WreathProductGroupAlgebras G n R :=
  LinearMap.mul R (WreathProductGroupAlgebras G n R)

/-- The Fourier transform `x ↦ (ρ_1(x), …, ρ_k(x))` of `F[G ≀ S_n]` over a field `F` for matrix
representations `ρ_l` of degrees `n_l`, with `ρ_l(x) := ∑ v, x_v ρ_l(v)`: the group algebra
Fourier transform of `G ≀ S_n`. The record takes a field whose characteristic does not divide
`|G|^n n!` and a list of pairwise nonisomorphic absolutely irreducible representations; the
definition applies to every family of representations and agrees with the record under these
conditions. It also accepts `n = 0`, which the record excludes. -/
noncomputable def wreathProductFourierTransform (G : Type*) [Group G] [Fintype G] (n : ℕ) (F : Type*) [Field F] (k : ℕ) (sizes : Fin k → ℕ)
    (ρ : (l : Fin k) → WreathProduct G n →* Matrix (Fin (sizes l)) (Fin (sizes l)) F) :
    WreathProductGroupAlgebras G n F →ₗ[F] ((l : Fin k) → Matrix (Fin (sizes l)) (Fin (sizes l)) F) :=
  groupAlgebraFourierTransform (WreathProduct G n) F k sizes ρ

end Catalogue
