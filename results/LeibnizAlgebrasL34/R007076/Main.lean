import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.LeibnizAlgebrasL34

/-! Over every field and for every `α`, multiplication in the Leibniz algebra `L³₄(α)` has tensor
rank at least `2`: the products `e_3 e_3 = e_1` and `e_2 e_3 = e_2` span a plane, and the
corresponding square submatrix of the third flattening is triangular with diagonal entries `1`. -/

namespace LeibnizAlgebrasL34.R007076

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` and for every `α ∈ F`, multiplication in `L³₄(α)` has tensor rank at least
`2`: the products `e_3 e_3 = e_1` and `e_2 e_3 = e_2` span a plane. -/
theorem main (F : Type*) [Field F] (α : F) : 2 ≤ bilinearRank (leibnizL34Multiplication F α) := by
  have h := le_tensorRank_of_triangular_third (LeibnizAlgebrasL34.tensor α) ![0, 1] ![(2, 2), (1, 2)]
    (fun a b hab => by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
        simp [LeibnizAlgebrasL34.tensor])
    (fun a => by fin_cases a <;> simp [LeibnizAlgebrasL34.tensor])
  exact h.trans_eq (algebraRank_structAlg (LeibnizAlgebrasL34.tensor α)).symm

end LeibnizAlgebrasL34.R007076
