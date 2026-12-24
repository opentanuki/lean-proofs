import Catalogue.PlanarRookMonoidAlgebras
import Catalogue.Properties.Support.MatricesSemigroups

/-! The properties of the planar rook monoid algebras `F[𝒫_n]` that the record O000289 asserts,
and their commutativity, which the record does not state.

* `F[𝒫_n]` is associative and unital (`isAssociative`, `isUnital`), being Mathlib's monoid algebra
  of the planar rook monoid.
* `F[𝒫_n]` is commutative for `n ≤ 1` (`isCommutative`), and not commutative for `n ≥ 2`, since
  the planar partial maps `1 ↦ 1` and `1 ↦ 2` compose to the empty map in one order and to
  `1 ↦ 2` in the other (`not_isCommutative`).

The record's claim that `ℂ[𝒫_n]` is semisimple, by Munn's theorem on the algebras of finite
inverse semigroups, is not proved here. -/

namespace Catalogue

open OpenTanuki Properties

namespace PlanarRookMonoidAlgebras

/-- `F[𝒫_n]` is associative. -/
theorem isAssociative (n : ℕ) (F : Type*) [Field F] :
    IsAssociative (PlanarRookMonoidAlgebras n F) :=
  isAssociative_of_semigroup _

/-- `F[𝒫_n]` is unital, with the identity bijection of `{1, …, n}` as its identity. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (PlanarRookMonoidAlgebras n F) :=
  isUnital_of_mulOneClass _

/-- `F[𝒫_n]` is commutative for `n ≤ 1`, since the elements of `𝒫_n` then commute. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (F : Type*) [Field F] :
    IsCommutative (PlanarRookMonoidAlgebras n F) := by
  refine ListMonoid.isCommutative_of_comm _ ?_
  interval_cases n <;> decide

/-- `F[𝒫_n]` is not commutative for `n ≥ 2`: the planar partial bijections `1 ↦ 1` and `1 ↦ 2` do
not commute. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    ¬IsCommutative (PlanarRookMonoidAlgebras n F) :=
  ListMonoid.partialMaps_not_isCommutative hn
    (by rw [IsPlanar, filter_pointWord n one_ne_zero]; decide)
    (by rw [IsPlanar, filter_pointWord n two_ne_zero]; decide) F

end PlanarRookMonoidAlgebras

end Catalogue
