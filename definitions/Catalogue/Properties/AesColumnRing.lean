import Catalogue.AesColumnRing
import Catalogue.Properties.AesField

/-! The properties of the AES column ring `F[x]/(x^4 + 1)` over the AES field `F` that the record
O000376 asserts.

* `F[x]/(x^4 + 1)` is a commutative ring, so it is unital, associative, and commutative
  (`isUnital`, `isAssociative`, `isCommutative`).
* In characteristic two, `x^4 + 1 = (x + 1)^4` (`X_pow_four_add_one`). Since `F` is a field and
  `x + 1` is irreducible, `F[x]/((x + 1)^4)` is local (`isLocal`).
* The classes of `x + 1` and `(x + 1)^3` are nonzero, since `x^4 + 1` divides neither, and their
  product is zero, so `F[x]/(x^4 + 1)` is not a field (`not_isField`).
* The class of `x + 1` is a nonzero nilpotent element, so `F[x]/(x^4 + 1)` is not semisimple
  (`not_isSemisimple`), a claim that the record does not make. -/

namespace Catalogue

open Polynomial Properties

namespace AesColumnRing

/-- The AES column ring is unital. -/
theorem isUnital : Properties.IsUnital AesColumnRing :=
  isUnital_of_mulOneClass

/-- The AES column ring is associative. -/
theorem isAssociative : Properties.IsAssociative AesColumnRing :=
  isAssociative_of_semigroup

/-- The AES column ring is commutative. -/
theorem isCommutative : Properties.IsCommutative AesColumnRing :=
  isCommutative_of_commMagma

/-- Over the AES field `F`, which has characteristic two, `x^4 + 1 = (x + 1)^4`. -/
theorem X_pow_four_add_one : (X ^ 4 + 1 : AesField[X]) = (X + C 1) ^ 4 := by
  have h2 : (2 : AesField[X]) = 0 := by
    rw [show (2 : AesField[X]) = algebraMap (ZMod 2) AesField[X] 2 by rw [map_ofNat],
      show (2 : ZMod 2) = 0 from rfl, map_zero]
  rw [C_1]
  linear_combination (-(2 * X ^ 3 + 3 * X ^ 2 + 2 * X)) * h2

/-- The AES column ring is local. -/
theorem isLocal : Properties.IsLocal AesColumnRing := by
  let := AesField.isField.toField
  unfold AesColumnRing
  rw [X_pow_four_add_one]
  exact isLocal_adjoinRoot_pow (irreducible_of_degree_eq_one (degree_X_add_C 1)) (by norm_num)

/-- The AES column ring is not a field. -/
theorem not_isField : ¬Properties.IsField AesColumnRing := by
  let := AesField.isField.toField
  have hmonic : (X ^ 4 + 1 : AesField[X]).Monic := by monicity!
  have hdeg : (X ^ 4 + 1 : AesField[X]).natDegree = 4 := by compute_degree!
  have h1 : (X + C 1 : AesField[X]).natDegree = 1 := by compute_degree!
  have h3 : ((X + C 1) ^ 3 : AesField[X]).natDegree = 3 := by compute_degree!
  refine not_isField_adjoinRoot (a := X + C 1) (b := (X + C 1) ^ 3)
    (by rw [X_pow_four_add_one]; ring)
    (fun h => ?_) (fun h => ?_)
  · exact adjoinRoot_mk_ne_zero hmonic (ne_zero_of_natDegree_gt (n := 0) (by omega)) (by omega)
      (AdjoinRoot.mk_eq_zero.2 h)
  · exact adjoinRoot_mk_ne_zero hmonic (ne_zero_of_natDegree_gt (n := 0) (by omega)) (by omega)
      (AdjoinRoot.mk_eq_zero.2 h)

/-- The AES column ring is not semisimple. -/
theorem not_isSemisimple : ¬Properties.IsSemisimple AesColumnRing := by
  let := AesField.isField.toField
  have hmonic : (X ^ 4 + 1 : AesField[X]).Monic := by monicity!
  have hdeg : (X ^ 4 + 1 : AesField[X]).natDegree = 4 := by compute_degree!
  have h1 : (X + C 1 : AesField[X]).natDegree = 1 := by compute_degree!
  refine not_isSemisimple_of_isNilpotent (x := AdjoinRoot.mk (X ^ 4 + 1) (X + C 1))
    ⟨4, ?_⟩ (adjoinRoot_mk_ne_zero hmonic (ne_zero_of_natDegree_gt (n := 0) (by omega)) (by omega))
  rw [← map_pow, ← X_pow_four_add_one, AdjoinRoot.mk_self]

end AesColumnRing

end Catalogue
