import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ZinbielAlgebrasZ45

/-! Over every field `F` and for every `α ∈ F`, the commutator `x y - y x` of the Zinbiel algebra
`Z⁴₅(α)` has tensor rank at most `2`: in coordinates, `x y - y x = 2 α (x_1 y_2 - x_2 y_1) e_4`, a
formula with two products of linear forms. -/

namespace ZinbielAlgebrasZ45.R008097

open OpenTanuki Catalogue Module

/-- Over every field `F` and for every `α ∈ F`, the commutator of `Z⁴₅(α)` has tensor rank at most
`2`. -/
theorem main (F : Type*) [Field F] (α : F) :
    bilinearRank (zinbielZ45Commutator F α) ≤ 2 := by
  let b := Catalogue.ZinbielAlgebrasZ45.basis F α
  have h := bilinearRank_le_card_of_eq_sum (Finset.univ : Finset (Fin 2))
    (f := zinbielZ45Commutator F α)
    ![b.coord 0, b.coord 1] ![b.coord 1, b.coord 0] ![(2 * α) • b 3, -((2 * α) • b 3)]
    fun x y => by
      rw [zinbielZ45Commutator, commutatorMap_apply]
      funext k
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [StructAlg.sub_apply, StructAlg.mul_apply, StructAlg.mul_apply]
      simp only [b, Catalogue.ZinbielAlgebrasZ45.basis, Basis.coord_apply, StructAlg.basis_repr,
        Fin.sum_univ_four]
      change _ = ((_ • ((2 * α) • StructAlg.basis 3) + _ • -((2 * α) • StructAlg.basis 3) :
        ZinbielAlgebrasZ45 F α) k)
      simp only [StructAlg.add_apply, StructAlg.smul_apply, StructAlg.neg_apply,
        StructAlg.basis_apply]
      fin_cases k <;> simp [ZinbielAlgebrasZ45.tensor]
      ring
  simpa using h

end ZinbielAlgebrasZ45.R008097
