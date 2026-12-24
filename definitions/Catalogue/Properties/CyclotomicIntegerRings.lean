import Catalogue.CyclotomicIntegerRings
import Catalogue.Properties.Support.Rings
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID

/-! The properties of the rings of cyclotomic integers `ℤ[ζ_n] = ℤ[x]/(Φ_n)` that the record
O000961 asserts, for `n ≥ 1`.

Mathlib proves that the ring of integers `𝓞 K` of the cyclotomic field `K := ℚ(ζ_n)` has the
power basis `1, ζ_n, …, ζ_n^(φ(n) - 1)` over `ℤ`, and the minimal polynomial of `ζ_n` over `ℤ` is
`Φ_n`, so `ℤ[x]/(Φ_n)` is isomorphic to `𝓞 K` (`equivRingOfIntegers`).

* `ℤ[ζ_n]` is unital, associative, and commutative (`isUnital`, `isAssociative`,
  `isCommutative`).
* `ℤ[ζ_n]` is a Dedekind domain, being isomorphic to the ring of integers of `ℚ(ζ_n)`
  (`isDedekindDomain`), hence an integral domain (`isIntegralDomain`), noetherian
  (`isNoetherianRing`), and reduced (`isReducedRing`).
* `ℤ[ζ_n]` is not a field, since `2` is not a unit (`not_isField`), hence not Artinian
  (`not_isArtinianRing`), and it is infinite (`not_isFiniteRing`).
* `ℤ[ζ_3]` and `ℤ[ζ_5]` are principal ideal domains, hence unique factorization domains
  (`isUniqueFactorizationDomain_three`, `isUniqueFactorizationDomain_five`), from Mathlib's
  proofs through the Minkowski bound that the rings of integers of `ℚ(ζ_3)` and `ℚ(ζ_5)` are
  principal; these are two of the thirty cases of the record's claim. -/

namespace Catalogue.CyclotomicIntegerRings

open Polynomial Properties NumberField

variable (n : ℕ)

/-- Let `n` be a natural number. Then `ℤ[ζ_n]` is unital, with identity `1`. -/
theorem isUnital : Properties.IsUnital (CyclotomicIntegerRings n) :=
  isUnital_of_mulOneClass

/-- Let `n` be a natural number. Then `ℤ[ζ_n]` is associative. -/
theorem isAssociative : IsAssociative (CyclotomicIntegerRings n) :=
  isAssociative_of_semigroup

/-- Let `n` be a natural number. Then `ℤ[ζ_n]` is commutative. -/
theorem isCommutative : IsCommutative (CyclotomicIntegerRings n) :=
  isCommutative_of_commMagma

variable [NeZero n]

/-- Mathlib's cyclotomic field `CyclotomicField n ℚ` is an `n`-th cyclotomic extension of `ℚ`. -/
local instance : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

/-- The minimal polynomial over `ℤ` of the integral primitive root of unity of `ℚ(ζ_n)` is
`Φ_n`. -/
private theorem minpoly_toInteger :
    minpoly ℤ (IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)).toInteger =
      cyclotomic n ℤ := by
  rw [← RingOfIntegers.minpoly_coe]
  exact (cyclotomic_eq_minpoly (IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ))
    (NeZero.pos n)).symm

/-- Let `n ≥ 1`. Then `ℤ[x]/(Φ_n)` is isomorphic to the ring of integers of the cyclotomic field
`ℚ(ζ_n)`, by the isomorphism that sends the class of `x` to a primitive `n`-th root of unity. -/
noncomputable def equivRingOfIntegers :
    CyclotomicIntegerRings n ≃ₐ[ℤ] 𝓞 (CyclotomicField n ℚ) :=
  AdjoinRoot.equiv' (cyclotomic n ℤ)
    (IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)).integralPowerBasis
    (by rw [IsPrimitiveRoot.integralPowerBasis_gen, minpoly_toInteger, AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self])
    (by rw [IsPrimitiveRoot.integralPowerBasis_gen, ← minpoly_toInteger, minpoly.aeval])

/-- Let `n ≥ 1`. Then `ℤ[ζ_n]` is a Dedekind domain, being isomorphic to the ring of integers of
the cyclotomic field `ℚ(ζ_n)`. -/
theorem isDedekindDomain : IsDedekindDomain (CyclotomicIntegerRings n) :=
  isDedekindDomain_of_ringEquiv (equivRingOfIntegers n).toRingEquiv

instance : IsDomain (CyclotomicIntegerRings n) :=
  (isDedekindDomain n).toIsDomain

/-- Let `n ≥ 1`. Then `ℤ[ζ_n]` is an integral domain. -/
theorem isIntegralDomain : IsIntegralDomain (CyclotomicIntegerRings n) :=
  ⟨isCommutative n, inferInstance⟩

/-- Let `n ≥ 1`. Then `ℤ[ζ_n]` is noetherian. -/
theorem isNoetherianRing : IsNoetherianRing (CyclotomicIntegerRings n) :=
  have := isDedekindDomain n
  inferInstance

/-- Let `n ≥ 1`. Then `ℤ[ζ_n]` is reduced. -/
theorem isReducedRing : IsReducedRing (CyclotomicIntegerRings n) :=
  inferInstanceAs (IsReduced (CyclotomicIntegerRings n))

/-- Let `n ≥ 1`. Then `ℤ[ζ_n]` is not a field, since `2` is not a unit. -/
theorem not_isField : ¬Properties.IsField (CyclotomicIntegerRings n) :=
  not_isField_of_basis (CyclotomicIntegerRings.basis n)

/-- Let `n ≥ 1`. Then `ℤ[ζ_n]` is not Artinian. -/
theorem not_isArtinianRing : ¬IsArtinianRing (CyclotomicIntegerRings n) :=
  not_isArtinianRing_of_not_isField (not_isField n)

/-- Let `n ≥ 1`. Then `ℤ[ζ_n]` is infinite. -/
theorem not_isFiniteRing : ¬IsFiniteRing (CyclotomicIntegerRings n) :=
  have : Nonempty (Fin n.totient) := ⟨⟨0, Nat.totient_pos.2 (NeZero.pos n)⟩⟩
  not_finite_of_basis_int (CyclotomicIntegerRings.basis n)

/-- Let `n ≥ 1` be such that the ring of integers of `ℚ(ζ_n)` is a principal ideal ring. Then
`ℤ[ζ_n]` is a unique factorization domain. -/
theorem isUniqueFactorizationDomain_of_pid
    (h : IsPrincipalIdealRing (𝓞 (CyclotomicField n ℚ))) :
    IsUniqueFactorizationDomain (CyclotomicIntegerRings n) := by
  have : IsPrincipalIdealRing (CyclotomicIntegerRings n) :=
    IsPrincipalIdealRing.of_surjective (equivRingOfIntegers n).symm.toRingEquiv.toRingHom
      (equivRingOfIntegers n).symm.surjective
  exact ⟨inferInstance, inferInstance⟩

/-- The ring `ℤ[ζ_3]` of Eisenstein integers is a unique factorization domain, since the ring of
integers of `ℚ(ζ_3)` is a principal ideal domain (Mathlib's `three_pid`, by the Minkowski bound). -/
theorem isUniqueFactorizationDomain_three : IsUniqueFactorizationDomain (CyclotomicIntegerRings 3) :=
  isUniqueFactorizationDomain_of_pid 3 (IsCyclotomicExtension.Rat.three_pid _)

/-- The ring `ℤ[ζ_5]` is a unique factorization domain, since the ring of integers of `ℚ(ζ_5)` is a
principal ideal domain (Mathlib's `five_pid`, by the Minkowski bound). -/
theorem isUniqueFactorizationDomain_five : IsUniqueFactorizationDomain (CyclotomicIntegerRings 5) :=
  isUniqueFactorizationDomain_of_pid 5 (IsCyclotomicExtension.Rat.five_pid _)

end Catalogue.CyclotomicIntegerRings
