import Catalogue.Integers
import Catalogue.Properties.Support.Rings
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! The properties of the integers `ℤ` that the record O000950 asserts.

* `ℤ` is unital, associative, and commutative (`isUnital`, `isAssociative`, `isCommutative`).
* `ℤ` is an integral domain (`isIntegralDomain`), Euclidean with the absolute value
  (`isEuclideanDomain`), a principal ideal domain (`isPrincipalIdealDomain`), a unique
  factorization domain (`isUniqueFactorizationDomain`), a Dedekind domain (`isDedekindDomain`),
  noetherian (`isNoetherianRing`), and reduced (`isReducedRing`), by Mathlib's instances for `ℤ`.
* `ℤ` is not a field (`not_isField`), hence not Artinian (`not_isArtinianRing`), not local, since
  `3 + (-2) = 1` with neither summand a unit (`not_isLocal`), and not finite (`not_isFiniteRing`). -/

namespace Catalogue.Integers

open Properties

/-- The integers `ℤ` are unital, with identity `1`. -/
theorem isUnital : Properties.IsUnital Integers :=
  isUnital_of_mulOneClass

/-- The integers `ℤ` are associative. -/
theorem isAssociative : IsAssociative Integers :=
  isAssociative_of_semigroup

/-- The integers `ℤ` are commutative. -/
theorem isCommutative : IsCommutative Integers :=
  isCommutative_of_commMagma

/-- The integers `ℤ` form an integral domain. -/
theorem isIntegralDomain : IsIntegralDomain Integers :=
  ⟨isCommutative, inferInstanceAs (IsDomain ℤ)⟩

/-- The integers `ℤ` form a Euclidean domain, with Mathlib's Euclidean structure given by division
with remainder and the absolute value. -/
theorem isEuclideanDomain : IsEuclideanDomain Integers :=
  ⟨Int.euclideanDomain, rfl⟩

/-- The integers `ℤ` form a principal ideal domain. -/
theorem isPrincipalIdealDomain : IsPrincipalIdealDomain Integers :=
  ⟨inferInstanceAs (IsDomain ℤ), inferInstanceAs (IsPrincipalIdealRing ℤ)⟩

/-- The integers `ℤ` form a unique factorization domain. -/
theorem isUniqueFactorizationDomain : IsUniqueFactorizationDomain Integers :=
  ⟨inferInstanceAs (IsDomain ℤ), inferInstanceAs (UniqueFactorizationMonoid ℤ)⟩

/-- The integers `ℤ` form a Dedekind domain. -/
theorem isDedekindDomain : IsDedekindDomain Integers :=
  inferInstanceAs (IsDedekindDomain ℤ)

/-- The integers `ℤ` form a noetherian ring. -/
theorem isNoetherianRing : IsNoetherianRing Integers :=
  inferInstanceAs (IsNoetherianRing ℤ)

/-- The integers `ℤ` form a reduced ring. -/
theorem isReducedRing : IsReducedRing Integers :=
  inferInstanceAs (IsReduced ℤ)

/-- The integers `ℤ` do not form a field. -/
theorem not_isField : ¬Properties.IsField Integers :=
  Int.not_isField

/-- The integers `ℤ` do not form an Artinian ring. -/
theorem not_isArtinianRing : ¬IsArtinianRing Integers :=
  not_isArtinianRing_of_not_isField Int.not_isField

/-- The integers `ℤ` do not form a local ring, since `3 + (-2) = 1` and neither `3` nor `-2` is a
unit. -/
theorem not_isLocal : ¬IsLocal Integers :=
  not_isLocal_of_add_eq_one (a := (3 : ℤ)) (b := -2) (by norm_num)
    (by rw [Int.isUnit_iff]; norm_num) (by rw [Int.isUnit_iff]; norm_num)

/-- The integers `ℤ` do not form a finite ring. -/
theorem not_isFiniteRing : ¬IsFiniteRing Integers :=
  not_finite_of_charZero

end Catalogue.Integers
