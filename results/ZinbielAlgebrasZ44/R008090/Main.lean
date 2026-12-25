import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ZinbielAlgebrasZ44

/-! Over every field `F` and for every `α ∈ F`, multiplication in the Zinbiel algebra `Z⁴₄(α)` has
tensor rank at most `2`: in coordinates, `xy = (x_1 - α x_2) y_1 e_3 + (x_1 - x_2) y_2 e_4`, a
formula with two products of linear forms. -/

namespace ZinbielAlgebrasZ44.R008090

open OpenTanuki Catalogue Module

/-- Over every field `F` and for every `α ∈ F`, multiplication in `Z⁴₄(α)` has tensor rank at most
`2`. -/
theorem main (F : Type*) [Field F] (α : F) :
    bilinearRank (zinbielZ44Multiplication F α) ≤ 2 := by
  let b := Catalogue.ZinbielAlgebrasZ44.basis F α
  have h := bilinearRank_le_card_of_eq_sum (Finset.univ : Finset (Fin 2))
    (f := zinbielZ44Multiplication F α)
    ![b.coord 0 - α • b.coord 1, b.coord 0 - b.coord 1] ![b.coord 0, b.coord 1] ![b 2, b 3]
    fun x y => by
      rw [zinbielZ44Multiplication, LinearMap.mul_apply']
      funext k
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [StructAlg.mul_apply]
      simp only [b, Catalogue.ZinbielAlgebrasZ44.basis, Basis.coord_apply, StructAlg.basis_repr,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      change _ = ((_ • StructAlg.basis 2 + _ • StructAlg.basis 3 : ZinbielAlgebrasZ44 F α) k)
      rw [StructAlg.add_apply, StructAlg.smul_apply, StructAlg.smul_apply, StructAlg.basis_apply,
        StructAlg.basis_apply]
      fin_cases k <;> simp [ZinbielAlgebrasZ44.tensor] <;> ring
  simpa using h

end ZinbielAlgebrasZ44.R008090
