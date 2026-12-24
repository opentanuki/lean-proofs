import Catalogue.CyclicGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties of the cyclic group algebras `R[C_n]` that the record O000355 asserts.

* Over every commutative ring `R`, `R[C_n]` is unital (`isUnital`), associative
  (`isAssociative`), and commutative (`isCommutative`).
* Over a field `F` in which `n ≠ 0`, `F[C_n]` is semisimple, by Maschke's theorem for the group
  `C_n` of order `n` (`isSemisimple`), and over a field in which `n = 0` it is not semisimple
  (`not_isSemisimple`).
* Over every field `F`, `F[C_n]` is Frobenius (`isFrobenius`).

The record takes `n ≥ 1`, which is the hypothesis `NeZero n` that makes `ℤ/n` a group. -/

namespace Catalogue.CyclicGroupAlgebras

open Properties GroupAndRepresentationAlgebras

variable (n : ℕ) [NeZero n]

/-- For every `n ≥ 1` and every commutative ring `R`, the cyclic group algebra `R[C_n]` is unital,
with identity `e_0`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (CyclicGroupAlgebras n R) :=
  monoidAlgebra_isUnital R _

/-- For every `n ≥ 1` and every commutative ring `R`, the cyclic group algebra `R[C_n]` is
associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (CyclicGroupAlgebras n R) :=
  monoidAlgebra_isAssociative R _

/-- For every `n ≥ 1` and every commutative ring `R`, the cyclic group algebra `R[C_n]` is
commutative. -/
theorem isCommutative (R : Type*) [CommRing R] : IsCommutative (CyclicGroupAlgebras n R) :=
  monoidAlgebra_isCommutative R _ mul_comm

/-- For every `n ≥ 1` and every field `F` in which `n` is invertible, that is, `n ≠ 0`, the cyclic
group algebra `F[C_n]` is semisimple, by Maschke's theorem for the group `C_n` of order `n`. -/
theorem isSemisimple (F : Type*) [Field F] (hn : (n : F) ≠ 0) :
    IsSemisimple (CyclicGroupAlgebras n F) :=
  monoidAlgebra_isSemisimple F _ (by rwa [Fintype.card_multiplicative, Fintype.card_fin])

/-- For every `n ≥ 1` and every field `F` in which `n = 0`, that is, whose characteristic divides
`n`, the cyclic group algebra `F[C_n]` is not semisimple. -/
theorem not_isSemisimple (F : Type*) [Field F] (hn : (n : F) = 0) :
    ¬IsSemisimple (CyclicGroupAlgebras n F) :=
  monoidAlgebra_not_isSemisimple F _ (by rwa [Fintype.card_multiplicative, Fintype.card_fin])

/-- For every `n ≥ 1` and every field `F`, the cyclic group algebra `F[C_n]` is Frobenius, with the
linear form taking the coefficient of `e_0`. -/
theorem isFrobenius (F : Type*) [Field F] : IsFrobenius F (CyclicGroupAlgebras n F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.CyclicGroupAlgebras
