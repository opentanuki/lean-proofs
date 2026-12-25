import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.KaplanskyJordanSuperalgebraK3

/-! Over every field in which `2` is invertible, multiplication in the Kaplansky superalgebra `K_3`
has tensor rank at most `7`, the number of pairs of basis elements with a nonzero product: only `z
z` and `w w` vanish. -/

namespace KaplanskyJordanSuperalgebraK3.R007067

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` in which `2` is invertible, multiplication in `K_3` has tensor rank at most
`7`: of the nine products of basis elements only `z z` and `w w` vanish. -/
theorem main (F : Type*) [Field F] [Invertible (2 : F)] :
    bilinearRank (kaplanskySuperalgebraMultiplication F) ≤ 7 := by
  have h := tensorRank_le_card_support_pairs (KaplanskyJordanSuperalgebraK3.tensor F)
    {(0, 0), (0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)} (fun i j hij o => by
      fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) hij | rfl)
  exact le_of_eq_of_le (algebraRank_structAlg (KaplanskyJordanSuperalgebraK3.tensor F))
    (h.trans_eq (by decide : _ = 7))

end KaplanskyJordanSuperalgebraK3.R007067
