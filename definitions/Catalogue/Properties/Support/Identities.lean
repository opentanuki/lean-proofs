import Catalogue.Properties.Basic

/-! Identities of a single binary operation that the vocabulary lists and `Properties/Basic.lean`
does not define, for any type with a multiplication.

* `IsIdempotent M`: the property `idempotent`, `xx = x` for every `x`.
* `IsMedial M`: the property `medial`, `(xy)(zw) = (xz)(yw)` for all `x, y, z, w`.
* `IsTotallySymmetric M`: the property `totally-symmetric`, commutativity and `x(xy) = y` for all
  `x, y`. -/

namespace Catalogue.Properties

/-- The property `idempotent`: `xx = x` for every `x ∈ M`. -/
def IsIdempotent (M : Type*) [Mul M] : Prop :=
  ∀ x : M, x * x = x

/-- The property `medial`: `(xy)(zw) = (xz)(yw)` for all `x, y, z, w ∈ M`. -/
def IsMedial (M : Type*) [Mul M] : Prop :=
  ∀ x y z w : M, (x * y) * (z * w) = (x * z) * (y * w)

/-- The property `totally-symmetric`: the product of `M` is commutative and `x(xy) = y` for all
`x, y ∈ M`, so that `xy = z` implies the same equation for every permutation of `x, y, z`. -/
def IsTotallySymmetric (M : Type*) [Mul M] : Prop :=
  IsCommutative M ∧ ∀ x y : M, x * (x * y) = y

end Catalogue.Properties
