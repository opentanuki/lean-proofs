import Catalogue.Basic

/-! The properties of algebras that the catalogue records, as predicates that every family can
use. Each predicate is named after a property of the catalogue's vocabulary and states it for a
type `A` with a product, such as an algebra over a commutative ring.

* `IsUnital A` (property `unital`): some element of `A` is a two-sided identity, Mathlib's
  `IsUnital`.
* `IsCommutative A` (property `commutative`): `xy = yx`, Mathlib's `IsMulCommutative`.
* `IsAssociative A` (property `associative`): `(xy)z = x(yz)`, Lean's `Std.Associative`.
* `IsAlternative A` (property `alternative`): `x(xy) = (xx)y` and `(yx)x = y(xx)`.
* `IsDivisionAlgebra A` (property `division-algebra`): `A` is not zero, and multiplication by a
  nonzero element on either side is a bijection of `A`. -/

namespace Catalogue.Properties

variable (A : Type*)

/-- The property `unital`: some element `e` of `A` is a two-sided identity, that is, `ex = x` and
`xe = x` for every `x ∈ A`, which is Mathlib's `IsUnital A`. -/
def IsUnital [Mul A] : Prop :=
  _root_.IsUnital A

/-- The property `commutative`: `xy = yx` for all `x, y ∈ A`, which is Mathlib's
`IsMulCommutative A`. -/
def IsCommutative [Mul A] : Prop :=
  IsMulCommutative A

/-- The property `associative`: `(xy)z = x(yz)` for all `x, y, z ∈ A`, which is Lean's
`Std.Associative` for the product of `A`. -/
def IsAssociative [Mul A] : Prop :=
  Std.Associative (fun x y : A => x * y)

/-- The property `alternative`: the left alternative law `x(xy) = (xx)y` and the right alternative
law `(yx)x = y(xx)` hold for all `x, y ∈ A`. -/
def IsAlternative [Mul A] : Prop :=
  ∀ x y : A, x * (x * y) = x * x * y ∧ y * x * x = y * (x * x)

/-- The property `division-algebra`: `A` has an element other than `0`, and for every nonzero
`a ∈ A` the left multiplication `x ↦ ax` and the right multiplication `x ↦ xa` are bijections of
`A`. -/
def IsDivisionAlgebra [Mul A] [Zero A] : Prop :=
  Nontrivial A ∧
    ∀ a : A, a ≠ 0 → Function.Bijective (fun x => a * x) ∧ Function.Bijective (fun x => x * a)

end Catalogue.Properties
