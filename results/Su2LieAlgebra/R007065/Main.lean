import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.Su2LieAlgebra

/-! Over every field, the bracket of `su(2)` has tensor rank at most `6`, the number of pairs of
basis elements with a nonzero bracket. The structure constants are images of integers, and `decide`
counts the pairs over the integers. -/

namespace Su2LieAlgebra.R007065

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the bracket of `su(2)` has tensor rank at most `6`, the number of pairs of
basis elements whose bracket is not zero. -/
theorem main (F : Type*) [Field F] :
    bilinearRank (su2LieBracket F) ≤ 6 := by
  have hT : ∀ a b c, So3LieAlgebra.tensor F a b c = (So3LieAlgebra.tensor ℤ a b c : F) := fun a b c => by simp only [So3LieAlgebra.tensor]; split_ifs <;> simp
  have h := tensorRank_le_card_int_support (So3LieAlgebra.tensor F) (So3LieAlgebra.tensor ℤ)
    (fun a b c hz => by rw [hT a b c, hz, Int.cast_zero])
  exact le_of_eq_of_le (algebraRank_structAlg (So3LieAlgebra.tensor F))
    (h.trans_eq (by decide : _ = 6))

end Su2LieAlgebra.R007065
