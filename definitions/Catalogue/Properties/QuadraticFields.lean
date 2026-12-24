import Catalogue.QuadraticFields
import Catalogue.Properties.Support.Rings
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Perfect

/-! The properties of the quadratic fields `ℚ(√d)` that the record O000957 asserts, for a nonsquare
integer `d`.

The field `ℚ(√d)` is the framework's model `MultiQuadModel ![d]` on the coordinates in the basis
`1, √d`, which is a field under the framework's square-class certificate
`checkSquareClasses ![d] = true`; for a nonsquare integer `d` the certificate holds
(`checkSquareClasses_eq_true`), and an instance supplies it from `Fact (¬IsSquare d)`.

* `ℚ(√d)` is unital, associative, and commutative for every integer `d` (`isUnital`,
  `isAssociative`, `isCommutative`).
* For a nonsquare `d`, `ℚ(√d)` is a field (`isField`), hence simple (`isSimple`), and as a field of
  characteristic `0` it is perfect (`perfectField`), separable over `ℚ`
  (`isSeparableExtension`), and infinite (`not_isFiniteRing`).
* For a nonsquare `d`, `ℚ(√d)` is Galois over `ℚ` (`isGaloisExtension`), being a separable
  extension of degree `2`. -/

namespace Catalogue.QuadraticFields

open OpenTanuki.FieldTheory Properties

/-- Let `d` be an integer that is not a square. Then the framework's square-class certificate
`checkSquareClasses ![d] = true` holds, since the only nonempty product of the radicands is `d`,
which is not the square of a rational number. -/
theorem checkSquareClasses_eq_true {d : ℤ} (hd : ¬IsSquare d) :
    MultiQuadModel.checkSquareClasses ![(d : ℚ)] = true := by
  rw [MultiQuadModel.checkSquareClasses_iff]
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · simpa [multiQuadFactor, Rat.isSquare_intCast_iff] using hd

instance (d : ℤ) [h : Fact (¬IsSquare d)] :
    Fact (MultiQuadModel.checkSquareClasses ![(d : ℚ)] = true) :=
  ⟨checkSquareClasses_eq_true h.out⟩

/-- Let `d` be an integer. Then `ℚ(√d)` is unital, with identity `1`. -/
theorem isUnital (d : ℤ) : Properties.IsUnital (QuadraticFields d) :=
  isUnital_of_mulOneClass

/-- Let `d` be an integer. Then `ℚ(√d)` is associative. -/
theorem isAssociative (d : ℤ) : IsAssociative (QuadraticFields d) :=
  isAssociative_of_semigroup

/-- Let `d` be an integer. Then `ℚ(√d)` is commutative. -/
theorem isCommutative (d : ℤ) : IsCommutative (QuadraticFields d) :=
  isCommutative_of_commMagma

/-- Let `d` be an integer that is not a square. Then `ℚ(√d)` is a field. -/
theorem isField {d : ℤ} (hd : ¬IsSquare d) : Properties.IsField (QuadraticFields d) :=
  have := Fact.mk hd
  Field.toIsField _

/-- Let `d` be an integer that is not a square. Then `ℚ(√d)` is simple. -/
theorem isSimple {d : ℤ} (hd : ¬IsSquare d) : IsSimple (QuadraticFields d) :=
  (isField hd).isSimple

/-- For a nonsquare integer `d`, the field `ℚ(√d)` has characteristic `0`. -/
private theorem charZero (d : ℤ) [Fact (¬IsSquare d)] : CharZero (QuadraticFields d) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (QuadraticFields d)).injective

/-- Let `d` be an integer that is not a square, so that `ℚ(√d)` is a field. Then this field is
perfect, being of characteristic `0`. -/
theorem perfectField (d : ℤ) [Fact (¬IsSquare d)] : PerfectField (QuadraticFields d) :=
  have := charZero d
  PerfectField.ofCharZero

/-- Let `d` be an integer that is not a square, so that `ℚ(√d)` is a field. Then this field is a
separable extension of `ℚ`, being a finite extension of a field of characteristic `0`. -/
theorem isSeparableExtension (d : ℤ) [Fact (¬IsSquare d)] :
    IsSeparableExtension ℚ (QuadraticFields d) :=
  have : Module.Finite ℚ (QuadraticFields d) := Module.Finite.of_basis (QuadraticFields.basis d)
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- Let `d` be an integer that is not a square, so that `ℚ(√d)` is a field. Then this field is a
Galois extension of `ℚ`, being a separable extension of degree `2`. -/
theorem isGaloisExtension (d : ℤ) [Fact (¬IsSquare d)] : IsGaloisExtension ℚ (QuadraticFields d) :=
  have : Module.Free ℚ (QuadraticFields d) := Module.Free.of_basis (QuadraticFields.basis d)
  have : Algebra.IsQuadraticExtension ℚ (QuadraticFields d) :=
    ⟨by rw [Module.finrank_eq_card_basis (QuadraticFields.basis d), Fintype.card_fin]⟩
  have : Algebra.IsSeparable ℚ (QuadraticFields d) := isSeparableExtension d
  Algebra.IsQuadraticExtension.isGalois ℚ (QuadraticFields d)

/-- Let `d` be an integer that is not a square. Then `ℚ(√d)` is infinite, being a field of
characteristic `0`. -/
theorem not_isFiniteRing {d : ℤ} (hd : ¬IsSquare d) : ¬IsFiniteRing (QuadraticFields d) :=
  have := Fact.mk hd
  have := charZero d
  not_finite_of_charZero

end Catalogue.QuadraticFields
