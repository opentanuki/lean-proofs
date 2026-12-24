import Catalogue.AlexanderQuandleAlgebras
import Catalogue.Properties.Families.QuandleAlgebras

/-! Basic properties of the Alexander quandle algebras `F[Alex(A, φ)]` (record O000281), the
algebras of the quandles `x * y := φ(x) + y - φ(y)`, over every field `F`.

* `F[Alex(A, φ)]` is not unital when `A` has two elements (`not_isUnital`), since every element of
  the quandle is idempotent and every right multiplication `x ↦ x * y` is injective.
* `F[Alex(A, φ)]` is commutative when `2φ(a) = a` for every `a ∈ A` (`isCommutative`), and not
  commutative otherwise (`not_isCommutative`), since `x * y - y * x = (2φ - 1)(x - y)`.
* `F[Alex(A, φ)]` is associative when `φ` is the identity (`isAssociative`), where `x * y = x`, and
  not associative otherwise (`not_isAssociative`), since `(a * 0) * 0 = φ(φ(a))` while
  `a * (0 * 0) = φ(a)`. -/

namespace Catalogue.AlexanderQuandleAlgebras

open Properties QuandleAlgebras

variable {A : Type*} [AddCommGroup A] [Fintype A] (φ : A ≃+ A) (F : Type*) [Field F]

omit [Fintype A] in
/-- The quandle operation of `Alex(A, φ)` on elements of `A`. -/
private theorem mul_eq (x y : AlexanderQuandle A φ) :
    x * y = AlexanderQuandle.mk φ (φ (AlexanderQuandle.val φ x) +
      (AlexanderQuandle.val φ y - φ (AlexanderQuandle.val φ y))) := rfl

/-- For every finite abelian group `A` with at least two elements, every automorphism `φ` of `A`,
and every field `F`, the Alexander quandle algebra `F[Alex(A, φ)]` is not unital. -/
theorem not_isUnital (hA : ∃ a b : A, a ≠ b) :
    ¬Properties.IsUnital (AlexanderQuandleAlgebras A φ F) := by
  obtain ⟨a, b, hab⟩ := hA
  refine monoidAlgebra_not_isUnital F (fun y x x' h => ?_) (fun y => ?_)
    (AlexanderQuandle.mk φ a) (AlexanderQuandle.mk φ b) hab
  · have h' : φ (AlexanderQuandle.val φ x) + (AlexanderQuandle.val φ y -
        φ (AlexanderQuandle.val φ y)) = φ (AlexanderQuandle.val φ x') +
        (AlexanderQuandle.val φ y - φ (AlexanderQuandle.val φ y)) := h
    exact φ.injective (add_right_cancel h')
  · show φ (AlexanderQuandle.val φ y) + (AlexanderQuandle.val φ y -
      φ (AlexanderQuandle.val φ y)) = AlexanderQuandle.val φ y
    abel

/-- For every finite abelian group `A`, every automorphism `φ` of `A` with `2φ(a) = a` for every
`a ∈ A`, and every field `F`, `F[Alex(A, φ)]` is commutative. -/
theorem isCommutative (h : ∀ a : A, φ a + φ a = a) :
    IsCommutative (AlexanderQuandleAlgebras A φ F) := by
  refine monoidAlgebra_isCommutative F fun x y => ?_
  rw [mul_eq, mul_eq]
  set u := AlexanderQuandle.val φ x
  set v := AlexanderQuandle.val φ y
  show φ u + (v - φ v) = φ v + (u - φ u)
  rw [← sub_eq_zero, show φ u + (v - φ v) - (φ v + (u - φ u)) =
    (φ u + φ u - u) - (φ v + φ v - v) by abel, h u, h v, sub_self, sub_self, sub_self]

/-- For every finite abelian group `A`, every automorphism `φ` of `A` with `2φ(a) ≠ a` for some
`a ∈ A`, and every field `F`, `F[Alex(A, φ)]` is not commutative. -/
theorem not_isCommutative (h : ∃ a : A, φ a + φ a ≠ a) :
    ¬IsCommutative (AlexanderQuandleAlgebras A φ F) := by
  obtain ⟨a, ha⟩ := h
  refine monoidAlgebra_not_isCommutative F (AlexanderQuandle.mk φ a) (AlexanderQuandle.mk φ 0)
    fun hc => ha ?_
  have hc' : φ a + (0 - φ 0) = φ 0 + (a - φ a) := hc
  rw [map_zero, sub_zero, add_zero, zero_add] at hc'
  have e : φ a + φ a = a - φ a + φ a := by rw [← hc']
  rw [e, sub_add_cancel]

/-- For every finite abelian group `A`, the identity automorphism `φ` of `A`, and every field `F`,
`F[Alex(A, φ)]` is associative. -/
theorem isAssociative (h : ∀ a : A, φ a = a) :
    IsAssociative (AlexanderQuandleAlgebras A φ F) := by
  have hx : ∀ x y : AlexanderQuandle A φ, x * y = x := fun x y => by
    rw [mul_eq, h, h, sub_self, add_zero]
    rfl
  exact monoidAlgebra_isAssociative F fun x y z => by rw [hx, hx, hx]

/-- For every finite abelian group `A`, every automorphism `φ` of `A` other than the identity, and
every field `F`, `F[Alex(A, φ)]` is not associative. -/
theorem not_isAssociative (h : ∃ a : A, φ a ≠ a) :
    ¬IsAssociative (AlexanderQuandleAlgebras A φ F) := by
  obtain ⟨a, ha⟩ := h
  refine monoidAlgebra_not_isAssociative F (AlexanderQuandle.mk φ a) (AlexanderQuandle.mk φ 0)
    (AlexanderQuandle.mk φ 0) fun hc => ha (φ.injective ?_)
  have hc' : φ (φ a + (0 - φ 0)) + (0 - φ 0) = φ a + ((φ 0 + (0 - φ 0)) - φ (φ 0 + (0 - φ 0))) :=
    hc
  simpa using hc'

end Catalogue.AlexanderQuandleAlgebras
