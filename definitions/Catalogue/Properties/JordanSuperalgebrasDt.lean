import Catalogue.JordanSuperalgebrasDt
import Catalogue.Properties.Support.Nonassociative

/-! The property of the Jordan superalgebras `D_t` that the record O000236 asserts: `D_t` is unital
over every field in which `2` is invertible and for every `t` (`isUnital`), with identity
`e_1 + e_2`, which fixes `e_1`, `e_2`, `z`, and `w` under multiplication on either side. -/

namespace Catalogue.JordanSuperalgebrasDt

open Properties Nonassoc

/-- For every field `F` in which `2` is invertible and every `t ∈ F`, `D_t` is unital, with
identity `e_1 + e_2`. -/
theorem isUnital (F : Type*) [Field F] [Invertible (2 : F)] (t : F) :
    Properties.IsUnital (JordanSuperalgebrasDt F t) :=
  isUnital_of_tensor_sum ![1, 1, 0, 0]
    (fun j k => by
      fin_cases j <;> fin_cases k <;> simp [tensor, Fin.sum_univ_four, inv_two_add_inv_two])
    (fun j k => by
      fin_cases j <;> fin_cases k <;> simp [tensor, Fin.sum_univ_four, inv_two_add_inv_two])

end Catalogue.JordanSuperalgebrasDt
