import Catalogue.QuaternionGroupAlgebra
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties of the group algebra `R[Q_8]` of the quaternion group that the record O000359
asserts, where `Q_8` is Mathlib's `QuaternionGroup 2`, in which `i := a_1`, `j := x a_0`, and
`k := x a_3`.

* Over every commutative ring `R`, `R[Q_8]` is unital (`isUnital`) and associative
  (`isAssociative`).
* Over every nonzero commutative ring `R`, `R[Q_8]` is not commutative (`not_isCommutative`), since
  `ij = k` and `ji = -k` (`i_mul_j`, `j_mul_i`).
* Over a field `F` in which `2 ≠ 0`, `F[Q_8]` is semisimple, by Maschke's theorem for the group
  `Q_8` of order `8` (`isSemisimple`), and in characteristic `2` it is not semisimple
  (`not_isSemisimple`).
* Over every field `F`, `F[Q_8]` is Frobenius (`isFrobenius`). -/

namespace Catalogue.QuaternionGroupAlgebra

open Properties GroupAndRepresentationAlgebras

/-- In `Q_8`, `ij = k`, where `i = a_1`, `j = x a_0`, and `k = x a_3`. -/
theorem i_mul_j : QuaternionGroup.a (1 : ZMod (2 * 2)) * QuaternionGroup.xa 0 = QuaternionGroup.xa 3 := by
  decide

/-- In `Q_8`, `ji = -k`, where `i = a_1`, `j = x a_0`, and `-k = x a_1`. -/
theorem j_mul_i : QuaternionGroup.xa (0 : ZMod (2 * 2)) * QuaternionGroup.a 1 = QuaternionGroup.xa 1 := by
  decide

/-- For every commutative ring `R`, the group algebra `R[Q_8]` is unital, with identity `e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (QuaternionGroupAlgebra R) :=
  monoidAlgebra_isUnital R _

/-- For every commutative ring `R`, the group algebra `R[Q_8]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (QuaternionGroupAlgebra R) :=
  monoidAlgebra_isAssociative R _

/-- For every nonzero commutative ring `R`, the group algebra `R[Q_8]` is not commutative, since
`e_i e_j = e_k` and `e_j e_i = e_{-k}` are different basis elements. -/
theorem not_isCommutative (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsCommutative (QuaternionGroupAlgebra R) :=
  monoidAlgebra_not_isCommutative R _ (g := QuaternionGroup.a 1) (h := QuaternionGroup.xa 0)
    (by rw [i_mul_j, j_mul_i]; decide)

/-- For every field `F` in which `2` is invertible, that is, `2 ≠ 0`, the group algebra `F[Q_8]` is
semisimple, by Maschke's theorem for the group `Q_8` of order `8`. -/
theorem isSemisimple (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    IsSemisimple (QuaternionGroupAlgebra F) :=
  monoidAlgebra_isSemisimple F _ (by
    rw [QuaternionGroup.card, show ((4 * 2 : ℕ) : F) = 2 * 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2)

/-- For every field `F` of characteristic `2`, that is, in which `2 = 0`, the group algebra
`F[Q_8]` is not semisimple. -/
theorem not_isSemisimple (F : Type*) [Field F] (h2 : (2 : F) = 0) :
    ¬IsSemisimple (QuaternionGroupAlgebra F) :=
  monoidAlgebra_not_isSemisimple F _ (by
    rw [QuaternionGroup.card, show ((4 * 2 : ℕ) : F) = 2 * 2 * 2 by norm_num, h2, mul_zero])

/-- For every field `F`, the group algebra `F[Q_8]` is Frobenius, with the linear form taking the
coefficient of `e_1`. -/
theorem isFrobenius (F : Type*) [Field F] : IsFrobenius F (QuaternionGroupAlgebra F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.QuaternionGroupAlgebra
