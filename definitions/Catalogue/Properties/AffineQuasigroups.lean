import Catalogue.AffineQuasigroups
import Catalogue.Properties.Support.LoopsQuasigroups

/-! The properties of the affine quasigroups `Aff(A; a, b, c)`, with the product
`x · y := ax + by + c` on a commutative ring `A`, that the record O000620 asserts, each with its
converse.

* `Aff(A; a, b, c)` is medial for all `a, b, c` (`isMedial`), because both `(x · y) · (z · w)` and
  `(x · z) · (y · w)` equal `a²x + ab(y + z) + b²w + (a + b + 1)c`.
* It is idempotent exactly when `a + b = 1` and `c = 0` (`isIdempotent_iff`), commutative exactly
  when `a = b` (`isCommutative_iff`), associative exactly when `a = b = 1` (`isAssociative_iff`),
  and unital exactly when `a = b = 1` (`isUnital_iff`), with the identity `-c`. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace AffineQuasigroups

variable {A : Type*} [CommRing A] (a b : Aˣ) (c : A)

/-- The underlying element of a product is `ax + by + c`. -/
theorem val_mul (x y : AffineQuasigroups A a b c) :
    val a b c (x * y) = a * val a b c x + b * val a b c y + c :=
  rfl

/-- Two elements are equal when their underlying elements of `A` are. -/
theorem ext_val {x y : AffineQuasigroups A a b c} (h : val a b c x = val a b c y) : x = y :=
  h

/-- The underlying element of `mk x` is `x`. -/
@[simp] theorem val_mk (x : A) : val a b c (mk a b c x) = x :=
  rfl

/-- The affine quasigroup `Aff(A; a, b, c)` is medial: `(x · y) · (z · w) = (x · z) · (y · w)`. -/
theorem isMedial : IsMedial (AffineQuasigroups A a b c) := by
  intro x y z w
  apply ext_val
  simp only [val_mul]
  ring

/-- The affine quasigroup `Aff(A; a, b, c)` is idempotent exactly when `a + b = 1` and `c = 0`. -/
theorem isIdempotent_iff :
    IsIdempotent (AffineQuasigroups A a b c) ↔ (a : A) + b = 1 ∧ c = 0 := by
  constructor
  · intro h
    have h0 := congrArg (val a b c) (h (mk a b c 0))
    have h1 := congrArg (val a b c) (h (mk a b c 1))
    simp only [val_mul, val_mk, mul_zero, zero_add, mul_one] at h0 h1
    refine ⟨?_, h0⟩
    rw [h0, add_zero] at h1
    exact h1
  · rintro ⟨hab, rfl⟩ x
    apply ext_val
    simp only [val_mul, add_zero, ← add_mul, hab, one_mul]

/-- The affine quasigroup `Aff(A; a, b, c)` is commutative exactly when `a = b`. -/
theorem isCommutative_iff : Properties.IsCommutative (AffineQuasigroups A a b c) ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (val a b c) (Properties.isCommutative_iff.1 h (mk a b c 1) (mk a b c 0))
    simp only [val_mul, val_mk, mul_one, mul_zero, add_zero, zero_add, add_left_inj] at h1
    exact Units.ext h1
  · rintro rfl
    rw [Properties.isCommutative_iff]
    intro x y
    apply ext_val
    simp only [val_mul]
    ring

/-- The affine quasigroup `Aff(A; a, b, c)` is associative exactly when `a = b = 1`. -/
theorem isAssociative_iff :
    Properties.IsAssociative (AffineQuasigroups A a b c) ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    have hx := congrArg (val a b c)
      (Properties.isAssociative_iff.1 h (mk a b c 1) (mk a b c 0) (mk a b c 0))
    have hz := congrArg (val a b c)
      (Properties.isAssociative_iff.1 h (mk a b c 0) (mk a b c 0) (mk a b c 1))
    have h0 := congrArg (val a b c)
      (Properties.isAssociative_iff.1 h (mk a b c 0) (mk a b c 0) (mk a b c 0))
    simp only [val_mul, val_mk, mul_one, mul_zero, zero_add, add_zero] at hx hz h0
    have ha : (a : A) * a = a := by linear_combination hx - h0
    have hb : (b : A) * b = b := by linear_combination h0 - hz
    refine ⟨Units.ext ?_, Units.ext ?_⟩
    · simpa using congrArg (fun t => (↑a⁻¹ : A) * t) ha
    · simpa using congrArg (fun t => (↑b⁻¹ : A) * t) hb
  · rintro ⟨rfl, rfl⟩
    rw [Properties.isAssociative_iff]
    intro x y z
    apply ext_val
    simp only [val_mul, Units.val_one, one_mul]
    ring

/-- The affine quasigroup `Aff(A; a, b, c)` is unital exactly when `a = b = 1`, and then `-c` is the
identity. -/
theorem isUnital_iff : Properties.IsUnital (AffineQuasigroups A a b c) ↔ a = 1 ∧ b = 1 := by
  constructor
  · rintro ⟨⟨e, he⟩⟩
    have hl0 := congrArg (val a b c) (he (mk a b c 0)).1
    have hl1 := congrArg (val a b c) (he (mk a b c 1)).1
    have hr0 := congrArg (val a b c) (he (mk a b c 0)).2
    have hr1 := congrArg (val a b c) (he (mk a b c 1)).2
    simp only [val_mul, val_mk, mul_one, mul_zero, add_zero, zero_add] at hl0 hl1 hr0 hr1
    exact ⟨Units.ext (by rw [Units.val_one]; linear_combination hr1 - hr0),
      Units.ext (by rw [Units.val_one]; linear_combination hl1 - hl0)⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨mk 1 1 c (-c), fun x => ⟨ext_val _ _ _ ?_, ext_val _ _ _ ?_⟩⟩⟩ <;>
      simp only [val_mul, val_mk, Units.val_one, one_mul] <;> ring

end AffineQuasigroups

end Catalogue
