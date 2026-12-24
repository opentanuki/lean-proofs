import Mathlib.Algebra.Group.Defs
import Mathlib.Basic.Finite.Defs

/-! The inverse semigroups: O000648 (Inverse semigroups).

A finite semigroup `S` is an inverse semigroup when every element `x ∈ S` has exactly one element
`y ∈ S` with `xyx = x` and `yxy = y`. The record's parameter is such a semigroup, so the
definition takes a finite Mathlib `Semigroup` with a proof of this condition. -/

namespace Catalogue

/-- A semigroup `S` is an inverse semigroup when every `x ∈ S` has exactly one `y ∈ S` with
`xyx = x` and `yxy = y`. -/
def IsInverseSemigroup (S : Type*) [Semigroup S] : Prop :=
  ∀ x : S, ∃! y : S, x * y * x = x ∧ y * x * y = y

/-- The finite inverse semigroup `S`, given as a finite semigroup with a proof that it is an
inverse semigroup. -/
abbrev InverseSemigroups (S : Type*) [Semigroup S] [Finite S] (_h : IsInverseSemigroup S) :
    Type _ := S

end Catalogue
