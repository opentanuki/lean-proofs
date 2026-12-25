import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.ZinbielAlgebraZ43

/-! Over every field, multiplication in the Zinbiel algebra `Z^4_3` has tensor rank at most `4`:
only four products of basis elements are nonzero, and `decide` counts them over the integers. -/

namespace ZinbielAlgebraZ43.R007073

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, multiplication in `Z^4_3` has tensor rank at most `4`, the number of
nonzero products of basis elements. -/
theorem main (F : Type*) [Field F] : bilinearRank (zinbielZ43Multiplication F) ≤ 4 := by
  have hT : ∀ a b c, ZinbielAlgebraZ43.tensor F a b c = (ZinbielAlgebraZ43.tensor ℤ a b c : F) := fun a b c => by simp only [ZinbielAlgebraZ43.tensor]; split_ifs <;> simp
  have h := tensorRank_le_card_int_support (ZinbielAlgebraZ43.tensor F) (ZinbielAlgebraZ43.tensor ℤ)
    (fun a b c hz => by rw [hT a b c, hz, Int.cast_zero])
  exact le_of_eq_of_le (algebraRank_structAlg (ZinbielAlgebraZ43.tensor F))
    (h.trans_eq (by decide : _ = 4))

end ZinbielAlgebraZ43.R007073
