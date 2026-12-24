import Catalogue.Properties.Transfer
import Mathlib.Algebra.MonoidAlgebra.Module

/-! Properties of the algebra `F[Q]` of a magma `Q`, such as a quandle, over a field `F`: the vector
space with basis `e_x`, `x ∈ Q`, and the product `e_x e_y := e_{xy}`, which is Mathlib's
`MonoidAlgebra F Q` for a type `Q` with a multiplication.

* `F[Q]` is commutative when the product of `Q` is (`monoidAlgebra_isCommutative`) and associative
  when the product of `Q` is (`monoidAlgebra_isAssociative`), since these identities hold on the
  basis.
* `F[Q]` is not commutative when two elements of `Q` do not commute
  (`monoidAlgebra_not_isCommutative`) and not associative when three elements of `Q` do not
  associate (`monoidAlgebra_not_isAssociative`), since `x ↦ e_x` is injective.
* `F[Q]` is not unital when `Q` has two elements, every element is idempotent, `xx = x`, and every
  right multiplication `x ↦ xy` is injective, as in every quandle (`monoidAlgebra_not_isUnital`):
  an identity `u` would have the coefficients `u_w = [w y = y] = [w = y]` for every `y`. -/

namespace Catalogue.Properties.QuandleAlgebras

open MonoidAlgebra

variable (F : Type*) [Field F] {Q : Type*} [Mul Q]

omit [Mul Q] in
/-- The basis element `e_x` of `F[Q]` is `single x 1`. -/
private theorem basis_eq (x : Q) : MonoidAlgebra.basis Q F x = single x 1 :=
  MonoidAlgebra.basis_apply F x

/-- `F[Q]` is commutative when the product of `Q` is commutative. -/
theorem monoidAlgebra_isCommutative (h : ∀ x y : Q, x * y = y * x) :
    IsCommutative (MonoidAlgebra F Q) :=
  isCommutative_of_basis (MonoidAlgebra.basis Q F) fun x y => by
    rw [basis_eq, basis_eq, single_mul_single, single_mul_single, h]

/-- `F[Q]` is associative when the product of `Q` is associative. -/
theorem monoidAlgebra_isAssociative (h : ∀ x y z : Q, x * y * z = x * (y * z)) :
    IsAssociative (MonoidAlgebra F Q) :=
  isAssociative_of_basis (MonoidAlgebra.basis Q F) fun x y z => by
    simp only [basis_eq, single_mul_single, h, mul_one]

/-- `F[Q]` is not commutative when two elements `x` and `y` of `Q` satisfy `xy ≠ yx`. -/
theorem monoidAlgebra_not_isCommutative (x y : Q) (h : x * y ≠ y * x) :
    ¬IsCommutative (MonoidAlgebra F Q) := fun hc => by
  have := isCommutative_iff.1 hc (single x (1 : F)) (single y 1)
  rw [single_mul_single, single_mul_single, mul_one, single_left_inj (one_ne_zero' F)] at this
  exact h this

/-- `F[Q]` is not associative when three elements `x`, `y`, and `z` of `Q` satisfy
`(xy)z ≠ x(yz)`. -/
theorem monoidAlgebra_not_isAssociative (x y z : Q) (h : x * y * z ≠ x * (y * z)) :
    ¬IsAssociative (MonoidAlgebra F Q) := fun ha => by
  have := isAssociative_iff.1 ha (single x (1 : F)) (single y 1) (single z 1)
  simp only [single_mul_single, mul_one] at this
  rw [single_left_inj (one_ne_zero' F)] at this
  exact h this

/-- `F[Q]` is not unital when `Q` has two distinct elements `y₁` and `y₂`, every element of `Q` is
idempotent, and every right multiplication `x ↦ xy` of `Q` is injective. -/
theorem monoidAlgebra_not_isUnital (hinj : ∀ y : Q, Function.Injective fun x => x * y)
    (hidem : ∀ y : Q, y * y = y) (y₁ y₂ : Q) (hne : y₁ ≠ y₂) :
    ¬Properties.IsUnital (MonoidAlgebra F Q) := by
  classical
  rintro ⟨⟨u, hu⟩⟩
  -- the coefficient of `e_{wy}` in `u e_y = e_y`
  have key : ∀ w y : Q, u.coeff w = if y = w * y then 1 else 0 := by
    intro w y
    have := congrArg (fun v : MonoidAlgebra F Q => v.coeff (w * y)) (hu (single y 1)).1
    rw [coeff_mul_single_eq_coeff_mul w (fun m _ => (hinj y).eq_iff), mul_one] at this
    rw [this, coeff_single, Finsupp.single_apply]
  have h1 := key y₁ y₁
  simp only [hidem, ↓reduceIte] at h1
  have h2 := key y₁ y₂
  rw [ite_eq_right fun h => hne ((hinj y₂) (show y₂ * y₂ = y₁ * y₂ by rw [← h, hidem y₂])).symm]
    at h2
  exact one_ne_zero (h1.symm.trans h2)

end Catalogue.Properties.QuandleAlgebras
