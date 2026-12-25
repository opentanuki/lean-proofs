import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.LeibnizAlgebrasL34

/-! Over every field and for every `α`, the commutator `(x, y) ↦ x y - y x` of the Leibniz algebra
`L³₄(α)` has tensor rank at most `4`: only the pairs `(e_1, e_3)`, `(e_3, e_1)`, `(e_2, e_3)`, and
`(e_3, e_2)` of basis elements can fail to commute. -/

namespace LeibnizAlgebrasL34.R007079

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` and for every `α ∈ F`, the commutator of `L³₄(α)` has tensor rank at most
`4`: only the pairs `(e_1, e_3)`, `(e_3, e_1)`, `(e_2, e_3)`, and `(e_3, e_2)` can fail to commute.
-/
theorem main (F : Type*) [Field F] (α : F) : bilinearRank (leibnizL34Commutator F α) ≤ 4 := by
  have h := tensorRank_le_card_support_pairs (fun i j k => LeibnizAlgebrasL34.tensor α i j k - LeibnizAlgebrasL34.tensor α j i k)
    {(0, 2), (2, 0), (1, 2), (2, 1)}
    (fun i j hij o => by
      fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) hij |
        simp [LeibnizAlgebrasL34.tensor])
  exact le_of_eq_of_le (bilinearRank_structAlg_commutator (LeibnizAlgebrasL34.tensor α))
    (h.trans_eq (by decide : _ = 4))

end LeibnizAlgebrasL34.R007079
