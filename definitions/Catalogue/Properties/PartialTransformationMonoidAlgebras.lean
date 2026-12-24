import Catalogue.PartialTransformationMonoidAlgebras
import Catalogue.Properties.Support.MatricesSemigroups

/-! The properties of the partial transformation monoid algebras `F[PT_n]` and of the algebras
`F[PO_n]` of order-preserving partial maps that the record O000295 asserts, and their
commutativity, which the record does not state.

* `F[PT_n]` and `F[PO_n]` are associative and unital (`isAssociative`, `isUnital`), being
  Mathlib's monoid algebras of these monoids.
* They are commutative for `n ≤ 1` (`isCommutative`), and not commutative for `n ≥ 2`, since the
  order-preserving partial maps `1 ↦ 1` and `1 ↦ 2` compose to the empty map in one order and to
  `1 ↦ 2` in the other (`not_isCommutative`). -/

namespace Catalogue

open OpenTanuki Properties

namespace PartialTransformationMonoidAlgebras

/-- `F[PT_n]` and `F[PO_n]` are associative. -/
theorem isAssociative (n : ℕ) (ordered : Bool) (F : Type*) [Field F] :
    IsAssociative (PartialTransformationMonoidAlgebras n ordered F) :=
  isAssociative_of_semigroup _

/-- `F[PT_n]` and `F[PO_n]` are unital, with the identity map of `{1, …, n}` as their
identity. -/
theorem isUnital (n : ℕ) (ordered : Bool) (F : Type*) [Field F] :
    Properties.IsUnital (PartialTransformationMonoidAlgebras n ordered F) :=
  isUnital_of_mulOneClass _

/-- `F[PT_n]` and `F[PO_n]` are commutative for `n ≤ 1`, since the elements of the monoid then
commute. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (ordered : Bool) (F : Type*) [Field F] :
    IsCommutative (PartialTransformationMonoidAlgebras n ordered F) := by
  refine ListMonoid.isCommutative_of_comm _ ?_
  interval_cases n <;> cases ordered <;> decide

/-- `F[PT_n]` and `F[PO_n]` are not commutative for `n ≥ 2`: the order-preserving partial maps
`1 ↦ 1` and `1 ↦ 2` do not commute. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (ordered : Bool) (F : Type*) [Field F] :
    ¬IsCommutative (PartialTransformationMonoidAlgebras n ordered F) :=
  ListMonoid.partialMaps_not_isCommutative hn
    (by rw [Admissible, filter_pointWord n one_ne_zero]; cases ordered <;> decide)
    (by rw [Admissible, filter_pointWord n two_ne_zero]; cases ordered <;> decide) F

end PartialTransformationMonoidAlgebras

end Catalogue
