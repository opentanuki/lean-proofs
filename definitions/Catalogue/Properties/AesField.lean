import Catalogue.AesField
import Catalogue.Properties.Families.FieldsAndRingsOfCryptography

/-! The properties of the AES field `K[y]/(m)`, `m := y^8 + y^4 + y^3 + y + 1`, over the field `K`
with two elements that the record O000375 asserts.

* `K[y]/(m)` is a commutative ring, so it is unital, associative, and commutative (`isUnital`,
  `isAssociative`, `isCommutative`).
* The polynomial `m` is irreducible (`irreducible`) by Ben-Or's test: for `d = 1, 2, 3, 4`, the
  element `y^(2^d) - y` of `K[y]/(m)` has an inverse, which is checked by evaluation on bit strings
  (`benOrCheck_inverses`). So `K[y]/(m)` is a field (`isField`), hence simple (`isSimple`). -/

namespace Catalogue

open Polynomial Properties

namespace AesField

/-- The AES field is unital. -/
theorem isUnital : Properties.IsUnital AesField :=
  isUnital_of_mulOneClass

/-- The AES field is associative. -/
theorem isAssociative : Properties.IsAssociative AesField :=
  isAssociative_of_semigroup

/-- The AES field is commutative. -/
theorem isCommutative : Properties.IsCommutative AesField :=
  isCommutative_of_commMagma

/-- The bit string `283` of `m := y^8 + y^4 + y^3 + y + 1` stands for `0` in `K[y]/(m)`. -/
theorem bitsEval_root : bitsEval (AdjoinRoot.root
    (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X])) 283 = 0 := by
  have h := AdjoinRoot.mk_self (f := (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]))
  simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  rw [show (283 : ℕ) = 2 ^ 8 + (2 ^ 4 + (2 ^ 3 + (2 ^ 1 + (2 ^ 0 + 0)))) from rfl,
    bitsEval_two_pow_add, bitsEval_two_pow_add, bitsEval_two_pow_add, bitsEval_two_pow_add,
    bitsEval_two_pow_add, bitsEval_zero]
  · linear_combination h
  all_goals norm_num

/-- The inverses of `y^(2^d) - y` in `K[y]/(m)` for `d = 1, 2, 3, 4`, as bit strings. -/
theorem benOrCheck_inverses : benOrCheck 8 283 2 [123, 170, 63, 81] = true := by
  decide +kernel

/-- The polynomial `m := y^8 + y^4 + y^3 + y + 1` is irreducible over the field with two
elements. -/
theorem irreducible : Irreducible (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) :=
  irreducible_of_benOrCheck (by compute_degree!) (by norm_num) bitsEval_root _ rfl
    benOrCheck_inverses

/-- The AES field is a field. -/
theorem isField : Properties.IsField AesField :=
  isField_adjoinRoot irreducible

/-- The AES field is simple. -/
theorem isSimple : Properties.IsSimple AesField :=
  isField.isSimple

end AesField

end Catalogue
