import Catalogue.FiniteAbelianGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties of the group algebras `R[A]` of the finite abelian groups
`A = ℤ_{n_1} × ⋯ × ℤ_{n_d}` that the record O000356 asserts.

* Over every commutative ring `R`, `R[A]` is unital (`isUnital`), associative (`isAssociative`),
  and commutative (`isCommutative`).
* Over a field `F` whose characteristic does not divide `n_1 n_2 ⋯ n_d`, the order of `A`, `F[A]` is
  semisimple, which is Maschke's theorem (`isSemisimple`), and when the characteristic divides that
  order it is not semisimple (`not_isSemisimple`).
* Over every field `F`, `F[A]` is Frobenius (`isFrobenius`).

The record takes `n_i ≥ 1`, which is the hypothesis `NeZero (n i)` that makes `ℤ_{n_i}` a group. -/

namespace Catalogue.FiniteAbelianGroupAlgebras

open Properties GroupAndRepresentationAlgebras

variable (d : ℕ) (n : Fin d → ℕ) [∀ i, NeZero (n i)]

/-- For all positive integers `n_1, …, n_d` and every commutative ring `R`, the group algebra
`R[ℤ_{n_1} × ⋯ × ℤ_{n_d}]` is unital, with identity `e_0`. -/
theorem isUnital (R : Type*) [CommRing R] :
    Properties.IsUnital (FiniteAbelianGroupAlgebras d n R) :=
  monoidAlgebra_isUnital R _

/-- For all positive integers `n_1, …, n_d` and every commutative ring `R`, the group algebra
`R[ℤ_{n_1} × ⋯ × ℤ_{n_d}]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] :
    IsAssociative (FiniteAbelianGroupAlgebras d n R) :=
  monoidAlgebra_isAssociative R _

/-- For all positive integers `n_1, …, n_d` and every commutative ring `R`, the group algebra
`R[ℤ_{n_1} × ⋯ × ℤ_{n_d}]` is commutative. -/
theorem isCommutative (R : Type*) [CommRing R] :
    IsCommutative (FiniteAbelianGroupAlgebras d n R) :=
  monoidAlgebra_isCommutative R _ mul_comm

/-- For all positive integers `n_1, …, n_d` and every field `F` whose characteristic does not divide
`n_1 n_2 ⋯ n_d`, the group algebra `F[ℤ_{n_1} × ⋯ × ℤ_{n_d}]` is semisimple, which is Maschke's
theorem. -/
theorem isSemisimple (F : Type*) [Field F] (hF : ¬ringChar F ∣ ∏ i, n i) :
    IsSemisimple (FiniteAbelianGroupAlgebras d n F) :=
  monoidAlgebra_isSemisimple F _ (by
    rw [Fintype.card_multiplicative, Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (natCast_ne_zero_iff F _).2 hF)

/-- For all positive integers `n_1, …, n_d` and every field `F` whose characteristic divides
`n_1 n_2 ⋯ n_d`, the group algebra `F[ℤ_{n_1} × ⋯ × ℤ_{n_d}]` is not semisimple. -/
theorem not_isSemisimple (F : Type*) [Field F] (hF : ringChar F ∣ ∏ i, n i) :
    ¬IsSemisimple (FiniteAbelianGroupAlgebras d n F) :=
  monoidAlgebra_not_isSemisimple F _ (by
    rw [Fintype.card_multiplicative, Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (CharP.cast_eq_zero_iff F (ringChar F) _).2 hF)

/-- For all positive integers `n_1, …, n_d` and every field `F`, the group algebra
`F[ℤ_{n_1} × ⋯ × ℤ_{n_d}]` is Frobenius, with the linear form taking the coefficient of `e_0`. -/
theorem isFrobenius (F : Type*) [Field F] : IsFrobenius F (FiniteAbelianGroupAlgebras d n F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.FiniteAbelianGroupAlgebras
