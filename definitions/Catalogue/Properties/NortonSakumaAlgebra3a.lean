import Catalogue.NortonSakumaAlgebra3a
import Catalogue.Properties.Support.Nonassociative

/-! The properties of the Norton-Sakuma algebra `3A` that the record O000222 asserts, over every
field of characteristic zero.

* `3A` is commutative (`isCommutative`), since the defining products are symmetric in the two
  factors.
* `3A` is unital (`isUnital`): `(16/21)(a_{-1} + a_0 + a_1) + (9/14) u_ρ` multiplies every basis
  element to itself, which is checked on the table of products. -/

namespace Catalogue.NortonSakumaAlgebra3a

open Properties Nonassoc

/-- For every field `F` of characteristic zero, the Norton-Sakuma algebra `3A` is commutative. -/
theorem isCommutative (F : Type*) [Field F] [CharZero F] :
    IsCommutative (NortonSakumaAlgebra3a F) :=
  StructAlg.isCommutative_iff_tensor.2 fun a b c => by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [tensor]

/-- For every field `F` of characteristic zero, `3A` is unital, with identity
`(16/21)(a_{-1} + a_0 + a_1) + (9/14) u_ρ`. -/
theorem isUnital (F : Type*) [Field F] [CharZero F] :
    Properties.IsUnital (NortonSakumaAlgebra3a F) :=
  isUnital_of_tensor_sum ![16 / 21, 16 / 21, 16 / 21, 9 / 14]
    (fun j k => by
      fin_cases j <;> fin_cases k <;> simp [tensor, Fin.sum_univ_four] <;> norm_num)
    (fun j k => by
      fin_cases j <;> fin_cases k <;> simp [tensor, Fin.sum_univ_four] <;> norm_num)

end Catalogue.NortonSakumaAlgebra3a
