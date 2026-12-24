import Catalogue.KacJordanSuperalgebraK10
import Catalogue.Properties.Support.Nonassociative

/-! The property of the Kac Jordan superalgebra `K_10` that the record O000237 asserts: `K_10` is
unital over every field in which `2` is invertible (`isUnital`), with identity `e_1 + e_2`, as
Kaygorodov's Remark A states; this is checked on the table of products. -/

namespace Catalogue.KacJordanSuperalgebraK10

open Properties Nonassoc

set_option maxHeartbeats 4000000 in
/-- For every field `F` in which `2` is invertible, `K_10` is unital, with identity `e_1 + e_2`. -/
theorem isUnital (F : Type*) [Field F] [Invertible (2 : F)] :
    Properties.IsUnital (KacJordanSuperalgebraK10 F) := by
  have hsum : ∀ f : Fin 10 → F,
      ∑ i, (![1, 0, 0, 0, 0, 1, 0, 0, 0, 0] : Fin 10 → F) i * f i = f 0 + f 5 := by
    intro f
    simp [Fin.sum_univ_succ]
  refine isUnital_of_tensor_sum ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0] (fun j k => ?_) (fun j k => ?_)
  · rw [hsum]
    fin_cases j <;> fin_cases k <;> simp [tensor, listed, inv_two_add_inv_two]
  · rw [hsum (fun i => tensor F j i k)]
    fin_cases j <;> fin_cases k <;> simp [tensor, listed, inv_two_add_inv_two]

end Catalogue.KacJordanSuperalgebraK10
