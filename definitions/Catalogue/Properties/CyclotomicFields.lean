import Catalogue.CyclotomicFields
import Catalogue.Properties.Support.Rings
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.Cyclotomic.Basic

/-! The properties of the cyclotomic fields `ℚ(ζ_n) = ℚ[x]/(Φ_n)` that the record O000960
asserts, for `n ≥ 1`.

The field `ℚ(ζ_n)` is the framework's model `CycModel n` on the coordinates in the power basis,
which carries the field structure for `n ≥ 1` and is isomorphic to Mathlib's cyclotomic field
`CyclotomicField n ℚ` (`CycModel.equivCyclotomicField`).

* `ℚ(ζ_n)` is unital, associative, and commutative (`isUnital`, `isAssociative`,
  `isCommutative`).
* `ℚ(ζ_n)` is a field (`isField`), hence simple (`isSimple`), and as a field of characteristic
  `0` it is perfect (`perfectField`), separable over `ℚ` (`isSeparableExtension`), and infinite
  (`not_isFiniteRing`).
* `ℚ(ζ_n)` is Galois over `ℚ` (`isGaloisExtension`), since Mathlib's cyclotomic field is. -/

namespace Catalogue.CyclotomicFields

open OpenTanuki.FieldTheory Properties

variable (n : ℕ)

/-- Let `n` be a natural number. Then `ℚ(ζ_n)` is unital, with identity `1`. -/
theorem isUnital : Properties.IsUnital (CyclotomicFields n) :=
  isUnital_of_mulOneClass

/-- Let `n` be a natural number. Then `ℚ(ζ_n)` is associative. -/
theorem isAssociative : IsAssociative (CyclotomicFields n) :=
  isAssociative_of_semigroup

/-- Let `n` be a natural number. Then `ℚ(ζ_n)` is commutative. -/
theorem isCommutative : IsCommutative (CyclotomicFields n) :=
  isCommutative_of_commMagma

variable [NeZero n]

/-- Let `n ≥ 1`. Then `ℚ(ζ_n)` is a field. -/
theorem isField : Properties.IsField (CyclotomicFields n) :=
  Field.toIsField _

/-- Let `n ≥ 1`. Then `ℚ(ζ_n)` is simple. -/
theorem isSimple : IsSimple (CyclotomicFields n) :=
  (isField n).isSimple

/-- Let `n ≥ 1`. Then the field `ℚ(ζ_n)` is perfect, being of characteristic `0`. -/
theorem perfectField : PerfectField (CyclotomicFields n) :=
  PerfectField.ofCharZero

/-- Let `n ≥ 1`. Then the field `ℚ(ζ_n)` is a separable extension of `ℚ`, being a finite extension
of a field of characteristic `0`. -/
theorem isSeparableExtension : IsSeparableExtension ℚ (CyclotomicFields n) :=
  have : Module.Finite ℚ (CyclotomicFields n) := Module.Finite.of_basis (CyclotomicFields.basis n)
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- Let `n ≥ 1`. Then the field `ℚ(ζ_n)` is a Galois extension of `ℚ`, being isomorphic to
Mathlib's cyclotomic field, which is Galois over `ℚ`. -/
theorem isGaloisExtension : IsGaloisExtension ℚ (CyclotomicFields n) :=
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have : IsGalois ℚ (CyclotomicField n ℚ) := IsCyclotomicExtension.isGalois {n} ℚ _
  IsGalois.of_algEquiv (CycModel.equivCyclotomicField n).symm

/-- Let `n ≥ 1`. Then `ℚ(ζ_n)` is infinite, being a field of characteristic `0`. -/
theorem not_isFiniteRing : ¬IsFiniteRing (CyclotomicFields n) :=
  not_finite_of_charZero

end Catalogue.CyclotomicFields
