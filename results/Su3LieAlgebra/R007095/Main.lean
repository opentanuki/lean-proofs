import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.Su3LieAlgebra

/-! Over the real numbers, the bracket of `su(3)` has tensor rank at most `8^2 = 64`: one product
for each pair of basis elements. -/

namespace Su3LieAlgebra.R007095

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over the real numbers, the bracket of `su(3)` has tensor rank at most `8^2`, one product for
each pair of basis elements. -/
theorem main : bilinearRank su3LieBracket ≤ 8 ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank su3LieBracket
  rw [finrank_eq_of_basis Su3LieAlgebra.basis] at h
  exact le_of_le_of_eq h (sq _).symm

end Su3LieAlgebra.R007095
