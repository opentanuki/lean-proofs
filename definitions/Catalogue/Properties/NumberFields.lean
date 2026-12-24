import Catalogue.NumberFields
import Catalogue.Properties.Support.Rings
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable

/-! The properties of the number fields `ℚ[x]/(f)` that the record O000962 asserts. The record
asks for a monic irreducible `f` of degree `n`; the statements use only that `f` is irreducible.

* `ℚ[x]/(f)` is unital, associative, and commutative for every `f` (`isUnital`, `isAssociative`,
  `isCommutative`).
* For an irreducible `f`, `ℚ[x]/(f)` is a field (`isField`), hence simple (`isSimple`), and as a
  field of characteristic `0` it is perfect (`perfectField`), separable over `ℚ`
  (`isSeparableExtension`), and infinite (`not_isFiniteRing`). -/

namespace Catalogue.NumberFields

open Polynomial Properties

/-- Let `f` be a polynomial over `ℚ`. Then `ℚ[x]/(f)` is unital, with identity `1`. -/
theorem isUnital (f : ℚ[X]) : Properties.IsUnital (NumberFields f) :=
  isUnital_of_mulOneClass

/-- Let `f` be a polynomial over `ℚ`. Then `ℚ[x]/(f)` is associative. -/
theorem isAssociative (f : ℚ[X]) : IsAssociative (NumberFields f) :=
  isAssociative_of_semigroup

/-- Let `f` be a polynomial over `ℚ`. Then `ℚ[x]/(f)` is commutative. -/
theorem isCommutative (f : ℚ[X]) : IsCommutative (NumberFields f) :=
  isCommutative_of_commMagma

/-- Let `f` be an irreducible polynomial over `ℚ`. Then `ℚ[x]/(f)` is a field. -/
theorem isField {f : ℚ[X]} (hf : Irreducible f) : Properties.IsField (NumberFields f) :=
  isField_adjoinRoot hf

/-- Let `f` be an irreducible polynomial over `ℚ`. Then `ℚ[x]/(f)` is simple. -/
theorem isSimple {f : ℚ[X]} (hf : Irreducible f) : IsSimple (NumberFields f) :=
  (isField hf).isSimple

/-- Let `f` be an irreducible polynomial over `ℚ`, so that `ℚ[x]/(f)` is a field. Then this field
is perfect, as every field of characteristic `0` is. -/
theorem perfectField (f : ℚ[X]) [Fact (Irreducible f)] : PerfectField (NumberFields f) :=
  have : CharZero (NumberFields f) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot f)).injective
  PerfectField.ofCharZero

/-- Let `f` be an irreducible polynomial over `ℚ`, so that `ℚ[x]/(f)` is a field. Then this field
is a separable extension of `ℚ`, being a finite extension of a field of characteristic `0`. -/
theorem isSeparableExtension (f : ℚ[X]) [Fact (Irreducible f)] :
    IsSeparableExtension ℚ (NumberFields f) :=
  have := (AdjoinRoot.powerBasis (Fact.out : Irreducible f).ne_zero).finite
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- Let `f` be an irreducible polynomial over `ℚ`. Then `ℚ[x]/(f)` is infinite, being a field of
characteristic `0`. -/
theorem not_isFiniteRing {f : ℚ[X]} (hf : Irreducible f) : ¬IsFiniteRing (NumberFields f) :=
  have := Fact.mk hf
  have : CharZero (NumberFields f) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot f)).injective
  not_finite_of_charZero

end Catalogue.NumberFields
