import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ZinbielAlgebrasZ45

/-! Over every field `F` and for every `α ∈ F`, multiplication in the Zinbiel algebra `Z⁴₅(α)` has
tensor rank at most `3`: in coordinates,
`xy = (x_1 (y_1 + α y_2) + x_2 (y_2 - α y_1) + x_3 y_3) e_4`, a formula with three products of
linear forms. -/

namespace ZinbielAlgebrasZ45.R008095

open OpenTanuki Catalogue Module

/-- Over every field `F` and for every `α ∈ F`, multiplication in `Z⁴₅(α)` has tensor rank at most
`3`. -/
theorem main (F : Type*) [Field F] (α : F) :
    bilinearRank (zinbielZ45Multiplication F α) ≤ 3 := by
  let b := Catalogue.ZinbielAlgebrasZ45.basis F α
  have h := bilinearRank_le_card_of_eq_sum (Finset.univ : Finset (Fin 3))
    (f := zinbielZ45Multiplication F α)
    ![b.coord 0, b.coord 1, b.coord 2]
    ![b.coord 0 + α • b.coord 1, b.coord 1 - α • b.coord 0, b.coord 2] ![b 3, b 3, b 3]
    fun x y => by
      rw [zinbielZ45Multiplication, LinearMap.mul_apply']
      funext k
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      rw [StructAlg.mul_apply]
      simp only [b, Catalogue.ZinbielAlgebrasZ45.basis, Basis.coord_apply, StructAlg.basis_repr,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      change _ = ((_ • StructAlg.basis 3 + _ • StructAlg.basis 3 + _ • StructAlg.basis 3 :
        ZinbielAlgebrasZ45 F α) k)
      simp only [StructAlg.add_apply, StructAlg.smul_apply, StructAlg.basis_apply]
      fin_cases k <;> simp [ZinbielAlgebrasZ45.tensor]
      ring
  simpa using h

end ZinbielAlgebrasZ45.R008095
