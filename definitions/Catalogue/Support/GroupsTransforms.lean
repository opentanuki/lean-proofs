import Catalogue.Basic
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Tensor.PowerIndex
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Definitions shared by the group algebras and transforms of the catalogue.

* `lexPiEquiv d n` numbers the tuples `(a_1, …, a_d)` with `0 ≤ a_i < n_i` in lexicographic
  order, so that `a_1` is the most significant digit.
* For a group `G` whose elements are listed by `e : G ≃ Fin N`, the basis
  `(MonoidAlgebra.basis G R).reindex e` of `R[G]` has the element `e_g` at index `e g`, and the
  product of two elements has the coefficients `z_h = ∑ g, x_g y_{g⁻¹h}`
  (`MonoidAlgebra.coeff_mul_eq_sum`).
* `matrixValuesExtension n ρ` extends maps `ρ_l : G → M_{n_l}(R)` linearly to
  `x ↦ (ρ_1(x), …, ρ_k(x))` with `ρ_l(x) := ∑ g, x_g ρ_l(g)`.
* `isPrincipalRoot_exp_neg n` says that `e^{-2πi/n}` is a principal `n`-th root of unity. -/

namespace Catalogue

open OpenTanuki Module Finset

/-! ### Lexicographic numbering of tuples -/

/-- The numbering of the tuples `(a_1, …, a_d)` with `0 ≤ a_i < n_i` in lexicographic order:
the tuple `a` has the number `a_1 n_2 ⋯ n_d + (number of (a_2, …, a_d))`. -/
def lexPiEquiv : (d : ℕ) → (n : Fin d → ℕ) → ((i : Fin d) → Fin (n i)) ≃ Fin (∏ i, n i)
  | 0, _ =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ i => i.elim0
      left_inv := fun _ => funext fun i => i.elim0
      right_inv := fun t => Fin.ext (by have := t.isLt; simp only [univ_eq_empty,
        prod_empty, Nat.lt_one_iff] at this; exact this.symm) }
  | d + 1, n =>
    (Fin.consEquiv fun i => Fin (n i)).symm.trans <|
      ((Equiv.refl _).prodCongr (lexPiEquiv d fun i : Fin d => n i.succ)).trans <|
        finProdFinEquiv.trans (finCongr (Fin.prod_univ_succ n).symm)

/-- The number of a tuple of length `d + 1` is `a_1 n_2 ⋯ n_{d+1}` plus the number of its tail. -/
theorem lexPiEquiv_succ_apply (d : ℕ) (n : Fin (d + 1) → ℕ) (a : (i : Fin (d + 1)) → Fin (n i)) :
    (lexPiEquiv (d + 1) n a : ℕ) =
      lexPiEquiv d (fun i : Fin d => n i.succ) (Fin.tail a) + (∏ i : Fin d, n i.succ) * a 0 := rfl

/-! ### Bases of group algebras -/

section GroupAlgebra

variable {G : Type*} {R : Type*} [CommRing R] {N : ℕ}

/-- The element of index `i` of the basis of `R[G]` listed by `e` is `e_g` for `g = e⁻¹ i`. -/
theorem reindexBasis_apply [Monoid G] (e : G ≃ Fin N) (i : Fin N) :
    (MonoidAlgebra.basis G R).reindex e i = MonoidAlgebra.single (e.symm i) 1 := by
  simp

/-- The coordinate of index `i` of an element of `R[G]` in the basis listed by `e` is its
coefficient at `e⁻¹ i`. -/
theorem reindexBasis_repr [Monoid G] (e : G ≃ Fin N) (x : MonoidAlgebra R G) (i : Fin N) :
    ((MonoidAlgebra.basis G R).reindex e).repr x i = x.coeff (e.symm i) := by
  simp [MonoidAlgebra.basis]

/-- The product of `x = ∑ g, x_g e_g` and `y = ∑ g, y_g e_g` in the group algebra of a finite
group has the coefficients `z_h = ∑ g, x_g y_{g⁻¹h}`. -/
theorem MonoidAlgebra.coeff_mul_eq_sum [Group G] [Fintype G] (x y : MonoidAlgebra R G) (h : G) :
    (x * y).coeff h = ∑ g, x.coeff g * y.coeff (g⁻¹ * h) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun g => by simp]

end GroupAlgebra

/-! ### Linear extension of matrix-valued maps on a group -/

/-- The linear map `x ↦ (ρ_1(x), …, ρ_k(x))` from `R[G]` to `M_{n_1}(R) × ⋯ × M_{n_k}(R)` that
extends maps `ρ_l : G → M_{n_l}(R)` linearly, `ρ_l(x) := ∑ g, x_g ρ_l(g)` for
`x = ∑ g, x_g e_g`. -/
noncomputable def matrixValuesExtension {G : Type*} {R : Type*} [CommRing R] {k : ℕ}
    (n : Fin k → ℕ) (ρ : (l : Fin k) → G → Matrix (Fin (n l)) (Fin (n l)) R) :
    MonoidAlgebra R G →ₗ[R] ((l : Fin k) → Matrix (Fin (n l)) (Fin (n l)) R) :=
  LinearMap.pi fun l =>
    Finsupp.linearCombination R (ρ l) ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The component `l` of `matrixValuesExtension n ρ x` is `∑ g, x_g ρ_l(g)`. -/
theorem matrixValuesExtension_apply {G : Type*} [Fintype G] {R : Type*} [CommRing R] {k : ℕ}
    (n : Fin k → ℕ) (ρ : (l : Fin k) → G → Matrix (Fin (n l)) (Fin (n l)) R)
    (x : MonoidAlgebra R G) (l : Fin k) :
    matrixValuesExtension n ρ x l = ∑ g, x.coeff g • ρ l g := by
  simp only [matrixValuesExtension, LinearMap.pi_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, MonoidAlgebra.coeffLinearEquiv_apply, Finsupp.linearCombination_apply]
  exact Finsupp.sum_fintype _ _ fun g => zero_smul R _

/-- The component `l` of the image of `r e_g` is `r ρ_l(g)`. -/
theorem matrixValuesExtension_single {G : Type*} {R : Type*} [CommRing R] {k : ℕ}
    (n : Fin k → ℕ) (ρ : (l : Fin k) → G → Matrix (Fin (n l)) (Fin (n l)) R) (g : G) (r : R)
    (l : Fin k) : matrixValuesExtension n ρ (MonoidAlgebra.single g r) l = r • ρ l g := by
  simp [matrixValuesExtension]

/-! ### Roots of unity -/

/-- `e^{-2πi/n}` is a principal `n`-th root of unity in the complex numbers for `n ≠ 0`. -/
theorem isPrincipalRoot_exp_neg (n : ℕ) (hn : n ≠ 0) :
    IsPrincipalRoot (Complex.exp (-2 * Real.pi * Complex.I / n)) n := by
  have h := (Complex.isPrimitiveRoot_exp n hn).inv
  rw [← Complex.exp_neg] at h
  convert IsPrincipalRoot.of_isPrimitiveRoot h using 2
  ring

end Catalogue
