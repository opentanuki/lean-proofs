import Catalogue.NumberFieldExtensions
import Catalogue.Properties.Support.Rings
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable

/-! The properties of the extensions `L = K[x]/(g)` of a number field `K` that the record O000965
asserts. The record asks for a monic irreducible `g` of degree `m`; the statements use only that
`g` is irreducible.

* `K[x]/(g)` is unital, associative, and commutative for every `g` (`isUnital`, `isAssociative`,
  `isCommutative`).
* For an irreducible `g`, `K[x]/(g)` is a field (`isField`), and as a field of characteristic `0` it
  is a separable extension of `K` (`isSeparableExtension`), perfect (`perfectField`), and infinite
  (`not_isFiniteRing`). -/

namespace Catalogue.NumberFieldExtensions

open Polynomial Properties

variable (K : Type*) [Field K] [NumberField K]

/-- Let `K` be a number field and `g` a polynomial over `K`. Then `K[x]/(g)` is unital, with
identity `1`. -/
theorem isUnital (g : K[X]) : Properties.IsUnital (NumberFieldExtensions K g) :=
  isUnital_of_mulOneClass

/-- Let `K` be a number field and `g` a polynomial over `K`. Then `K[x]/(g)` is associative. -/
theorem isAssociative (g : K[X]) : IsAssociative (NumberFieldExtensions K g) :=
  isAssociative_of_semigroup

/-- Let `K` be a number field and `g` a polynomial over `K`. Then `K[x]/(g)` is commutative. -/
theorem isCommutative (g : K[X]) : IsCommutative (NumberFieldExtensions K g) :=
  isCommutative_of_commMagma

/-- Let `K` be a number field and `g` an irreducible polynomial over `K`. Then `K[x]/(g)` is a
field. -/
theorem isField {g : K[X]} (hg : Irreducible g) : Properties.IsField (NumberFieldExtensions K g) :=
  isField_adjoinRoot hg

/-- Let `K` be a number field and `g` an irreducible polynomial over `K`, so that `K[x]/(g)` is a
field. Then this field is a separable extension of `K`, being a finite extension of a field of
characteristic `0`. -/
theorem isSeparableExtension (g : K[X]) [Fact (Irreducible g)] :
    IsSeparableExtension K (NumberFieldExtensions K g) :=
  have := (AdjoinRoot.powerBasis (Fact.out : Irreducible g).ne_zero).finite
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- Let `K` be a number field and `g` an irreducible polynomial over `K`, so that `K[x]/(g)` is a
field. Then this field is perfect, as every field of characteristic `0` is. -/
theorem perfectField (g : K[X]) [Fact (Irreducible g)] : PerfectField (NumberFieldExtensions K g) :=
  have : CharZero (NumberFieldExtensions K g) :=
    charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot g)).injective
  PerfectField.ofCharZero

/-- Let `K` be a number field and `g` an irreducible polynomial over `K`. Then `K[x]/(g)` is
infinite, being a field of characteristic `0`. -/
theorem not_isFiniteRing {g : K[X]} (hg : Irreducible g) :
    ¬IsFiniteRing (NumberFieldExtensions K g) :=
  have := Fact.mk hg
  have : CharZero (NumberFieldExtensions K g) :=
    charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot g)).injective
  not_finite_of_charZero

end Catalogue.NumberFieldExtensions
