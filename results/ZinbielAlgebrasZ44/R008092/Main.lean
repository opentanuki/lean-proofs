import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ZinbielAlgebrasZ44

/-! Over every field `F` and for every `α ∈ F`, the commutator `x y - y x` of the Zinbiel algebra
`Z⁴₄(α)` has tensor rank at most `2`: in coordinates,
`x y - y x = (x_1 y_2 - x_2 y_1) (α e_3 + e_4)`, a formula with two products of linear forms. -/

namespace ZinbielAlgebrasZ44.R008092

open OpenTanuki Catalogue Module

/-- Over every field `F` and for every `α ∈ F`, the commutator of `Z⁴₄(α)` has tensor rank at most
`2`. -/
theorem main (F : Type*) [Field F] (α : F) :
    bilinearRank (zinbielZ44Commutator F α) ≤ 2 := by
  let b := Catalogue.ZinbielAlgebrasZ44.basis F α
  have h := bilinearRank_le_card_of_eq_sum (Finset.univ : Finset (Fin 2))
    (f := zinbielZ44Commutator F α)
    ![b.coord 0, b.coord 1] ![b.coord 1, b.coord 0] ![α • b 2 + b 3, -(α • b 2 + b 3)]
    fun x y => by
      rw [zinbielZ44Commutator, commutatorMap_apply]
      funext k
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [StructAlg.sub_apply, StructAlg.mul_apply, StructAlg.mul_apply]
      simp only [b, Catalogue.ZinbielAlgebrasZ44.basis, Basis.coord_apply, StructAlg.basis_repr,
        Fin.sum_univ_four]
      change _ = ((_ • (α • StructAlg.basis 2 + StructAlg.basis 3) +
        _ • -(α • StructAlg.basis 2 + StructAlg.basis 3) : ZinbielAlgebrasZ44 F α) k)
      simp only [StructAlg.add_apply, StructAlg.smul_apply, StructAlg.neg_apply,
        StructAlg.basis_apply]
      fin_cases k <;> simp [ZinbielAlgebrasZ44.tensor] <;> ring
  simpa using h

end ZinbielAlgebrasZ44.R008092
