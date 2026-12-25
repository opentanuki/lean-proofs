import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.LeibnizAlgebrasL34

/-! Over every field and for every `α`, multiplication in the Leibniz algebra `L³₄(α)` has tensor
rank at most `4`: only the products `e_1 e_3`, `e_2 e_3`, `e_3 e_2`, and `e_3 e_3` of basis elements
can be nonzero. -/

namespace LeibnizAlgebrasL34.R007077

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` and for every `α ∈ F`, multiplication in `L³₄(α)` has tensor rank at most
`4`: only the products `e_1 e_3`, `e_2 e_3`, `e_3 e_2`, and `e_3 e_3` can be nonzero. -/
theorem main (F : Type*) [Field F] (α : F) : bilinearRank (leibnizL34Multiplication F α) ≤ 4 := by
  have h := tensorRank_le_card_support_pairs (LeibnizAlgebrasL34.tensor α) {(0, 2), (1, 2), (2, 1), (2, 2)}
    (fun i j hij o => by
      fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) hij |
        simp [LeibnizAlgebrasL34.tensor])
  exact le_of_eq_of_le (algebraRank_structAlg (LeibnizAlgebrasL34.tensor α))
    (h.trans_eq (by decide : _ = 4))

end LeibnizAlgebrasL34.R007077
