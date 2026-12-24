import OpenTanuki.Structures.Quasigroup
import Mathlib.Algebra.Ring.Units
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-! The affine quasigroups: O000620 (Affine quasigroups).

For a commutative ring `A` with identity, units `a, b` of `A`, and `c ∈ A`, the affine quasigroup
`Aff(A; a, b, c)` is a copy of `A` with the product `x · y := ax + by + c`, the left division
`x \ y := b⁻¹(y - ax - c)`, and the right division `x / y := a⁻¹(x - by - c)`. -/

namespace Catalogue

open OpenTanuki Structures

/-- The affine quasigroup `Aff(A; a, b, c)`: a copy of the commutative ring `A` with the product
`x · y := ax + by + c` for units `a, b` and an element `c` of `A`. -/
def AffineQuasigroups (A : Type*) [CommRing A] (_a _b : Aˣ) (_c : A) : Type _ := A

namespace AffineQuasigroups

variable {A : Type*} [CommRing A] (a b : Aˣ) (c : A)

/-- The element of `Aff(A; a, b, c)` given by `x ∈ A`. -/
def mk (x : A) : AffineQuasigroups A a b c := x

/-- The element of `A` underlying an element of `Aff(A; a, b, c)`. -/
def val (x : AffineQuasigroups A a b c) : A := x

/-- The product `x · y := ax + by + c` and the divisions `x \ y := b⁻¹(y - ax - c)` and
`x / y := a⁻¹(x - by - c)`. -/
instance : Quasigroup (AffineQuasigroups A a b c) where
  mul x y := mk a b c (a * val a b c x + b * val a b c y + c)
  ldiv x y := mk a b c (↑b⁻¹ * (val a b c y - a * val a b c x - c))
  rdiv x y := mk a b c (↑a⁻¹ * (val a b c x - b * val a b c y - c))
  mul_ldiv x y := by
    change (a : A) * val a b c x + b * (↑b⁻¹ * (val a b c y - a * val a b c x - c)) + c = val a b c y
    rw [← mul_assoc, Units.mul_inv, one_mul]
    ring
  ldiv_mul x y := by
    change (↑b⁻¹ : A) * ((a * val a b c x + b * val a b c y + c) - a * val a b c x - c) = val a b c y
    rw [show (a : A) * val a b c x + b * val a b c y + c - a * val a b c x - c = b * val a b c y by ring, ← mul_assoc, Units.inv_mul, one_mul]
  rdiv_mul x y := by
    change (a : A) * (↑a⁻¹ * (val a b c x - b * val a b c y - c)) + b * val a b c y + c = val a b c x
    rw [← mul_assoc, Units.mul_inv, one_mul]
    ring
  mul_rdiv x y := by
    change (↑a⁻¹ : A) * ((a * val a b c x + b * val a b c y + c) - b * val a b c y - c) = val a b c x
    rw [show (a : A) * val a b c x + b * val a b c y + c - b * val a b c y - c = a * val a b c x by ring, ← mul_assoc, Units.inv_mul, one_mul]

/-- The product on elements of `A`. -/
theorem mk_mul_mk (x y : A) : mk a b c x * mk a b c y = mk a b c (a * x + b * y + c) := rfl

/-- Equality in the quasigroup is equality in `A`. -/
instance [DecidableEq A] : DecidableEq (AffineQuasigroups A a b c) := inferInstanceAs (DecidableEq A)

/-- The quasigroup has the elements of `A`. -/
instance [Fintype A] : Fintype (AffineQuasigroups A a b c) := inferInstanceAs (Fintype A)

/-- The numbering of `Aff(A; a, b, c)` by a numbering `e` of `A`. -/
def equiv {N : ℕ} (e : A ≃ Fin N) : AffineQuasigroups A a b c ≃ Fin N := e

end AffineQuasigroups

end Catalogue
