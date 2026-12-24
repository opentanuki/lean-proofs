import Catalogue.ConjugationQuandleAlgebras
import Catalogue.Properties.Families.QuandleAlgebras

/-! Basic properties of the conjugation quandle algebras `F[Conj(G)]` (record O000282), the
algebras of the quandles `a ◁ b := b⁻¹ a b` of finite groups `G`, over every field `F`.

* `F[Conj(G)]` is not unital when `G` is not trivial (`not_isUnital`), since every element of the
  quandle is idempotent and every right multiplication `a ↦ a ◁ b` is injective.
* `F[Conj(G)]` is not commutative when `G` is not trivial (`not_isCommutative`), since `1 ◁ b = 1`
  while `b ◁ 1 = b`.
* `F[Conj(G)]` is associative when `G` is abelian (`isAssociative`), where `a ◁ b = a`, and not
  associative otherwise (`not_isAssociative`), since `(a ◁ 1) ◁ b = b⁻¹ a b` while
  `a ◁ (1 ◁ b) = a`. -/

namespace Catalogue.ConjugationQuandleAlgebras

open Properties QuandleAlgebras

variable {G : Type*} [Group G] [Fintype G] (F : Type*) [Field F]

omit [Fintype G] in
/-- The quandle operation of `Conj(G)` on elements of `G`. -/
private theorem mul_eq (a b : ConjugationQuandle G) :
    a * b = ConjugationQuandle.mk ((ConjugationQuandle.val b)⁻¹ * ConjugationQuandle.val a *
      ConjugationQuandle.val b) := rfl

/-- For every finite group `G` with at least two elements and every field `F`, the conjugation
quandle algebra `F[Conj(G)]` is not unital. -/
theorem not_isUnital (hG : ∃ a b : G, a ≠ b) :
    ¬Properties.IsUnital (ConjugationQuandleAlgebras G F) := by
  obtain ⟨a, b, hab⟩ := hG
  refine monoidAlgebra_not_isUnital F (fun y x x' h => ?_) (fun y => ?_)
    (ConjugationQuandle.mk a) (ConjugationQuandle.mk b) hab
  · have h' : (ConjugationQuandle.val y)⁻¹ * ConjugationQuandle.val x * ConjugationQuandle.val y =
        (ConjugationQuandle.val y)⁻¹ * ConjugationQuandle.val x' * ConjugationQuandle.val y := h
    exact (mul_left_cancel (mul_right_cancel h') :
      ConjugationQuandle.val x = ConjugationQuandle.val x')
  · show (ConjugationQuandle.val y)⁻¹ * ConjugationQuandle.val y * ConjugationQuandle.val y =
      ConjugationQuandle.val y
    rw [inv_mul_cancel, one_mul]

/-- For every finite group `G` with at least two elements and every field `F`, `F[Conj(G)]` is not
commutative. -/
theorem not_isCommutative (hG : ∃ a b : G, a ≠ b) :
    ¬IsCommutative (ConjugationQuandleAlgebras G F) := by
  obtain ⟨b, hb⟩ : ∃ b : G, b ≠ 1 := by
    obtain ⟨a, b, hab⟩ := hG
    by_cases ha : a = 1
    · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩
  refine monoidAlgebra_not_isCommutative F (ConjugationQuandle.mk 1) (ConjugationQuandle.mk b)
    fun hc => hb ?_
  have hc' : b⁻¹ * 1 * b = (1 : G)⁻¹ * b * 1 := hc
  rw [mul_one, inv_mul_cancel, inv_one, one_mul, mul_one] at hc'
  exact hc'.symm

/-- For every finite abelian group `G` and every field `F`, `F[Conj(G)]` is associative. -/
theorem isAssociative (h : ∀ a b : G, a * b = b * a) :
    IsAssociative (ConjugationQuandleAlgebras G F) := by
  have hx : ∀ x y : ConjugationQuandle G, x * y = x := fun x y => by
    rw [mul_eq, h _ (ConjugationQuandle.val x), mul_assoc, inv_mul_cancel, mul_one]
    rfl
  exact monoidAlgebra_isAssociative F fun x y z => by rw [hx, hx, hx]

/-- For every finite group `G` that is not abelian and every field `F`, `F[Conj(G)]` is not
associative. -/
theorem not_isAssociative (h : ∃ a b : G, a * b ≠ b * a) :
    ¬IsAssociative (ConjugationQuandleAlgebras G F) := by
  obtain ⟨a, b, hab⟩ := h
  refine monoidAlgebra_not_isAssociative F (ConjugationQuandle.mk a) (ConjugationQuandle.mk 1)
    (ConjugationQuandle.mk b) fun hc => hab ?_
  have hc' : b⁻¹ * ((1 : G)⁻¹ * a * 1) * b = ((b⁻¹ * 1 * b)⁻¹ * a * (b⁻¹ * 1 * b)) := hc
  rw [inv_one, one_mul, mul_one, mul_one, inv_mul_cancel, inv_one, one_mul, mul_one] at hc'
  calc a * b = b * (b⁻¹ * a * b) := by group
    _ = b * a := by rw [hc']

end Catalogue.ConjugationQuandleAlgebras
