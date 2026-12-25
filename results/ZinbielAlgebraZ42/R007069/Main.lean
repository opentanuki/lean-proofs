import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.ZinbielAlgebraZ42

/-! Over every field, multiplication in the Zinbiel algebra `Z^4_2` has tensor rank at most `4`:
only four products of basis elements are nonzero, and `decide` counts them over the integers. -/

namespace ZinbielAlgebraZ42.R007069

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, multiplication in `Z^4_2` has tensor rank at most `4`, the number of
nonzero products of basis elements. -/
theorem main (F : Type*) [Field F] : bilinearRank (zinbielZ42Multiplication F) ≤ 4 := by
  have hT : ∀ a b c, ZinbielAlgebraZ42.tensor F a b c = (ZinbielAlgebraZ42.tensor ℤ a b c : F) := fun a b c => by simp only [ZinbielAlgebraZ42.tensor]; split_ifs <;> simp
  have h := tensorRank_le_card_int_support (ZinbielAlgebraZ42.tensor F) (ZinbielAlgebraZ42.tensor ℤ)
    (fun a b c hz => by rw [hT a b c, hz, Int.cast_zero])
  exact le_of_eq_of_le (algebraRank_structAlg (ZinbielAlgebraZ42.tensor F))
    (h.trans_eq (by decide : _ = 4))

end ZinbielAlgebraZ42.R007069
