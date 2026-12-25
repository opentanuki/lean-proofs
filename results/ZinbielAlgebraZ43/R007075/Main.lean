import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.ZinbielAlgebraZ43

/-! Over every field, the commutator `(x, y) ↦ x y - y x` of the Zinbiel algebra `Z^4_3` has tensor
rank at most `4`, the number of pairs of basis elements that do not commute; `decide` counts them
over the integers. -/

namespace ZinbielAlgebraZ43.R007075

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the commutator of `Z^4_3` has tensor rank at most `4`, the number of pairs
of basis elements that do not commute. -/
theorem main (F : Type*) [Field F] : bilinearRank (zinbielZ43Commutator F) ≤ 4 := by
  have hT : ∀ a b c, ZinbielAlgebraZ43.tensor F a b c = (ZinbielAlgebraZ43.tensor ℤ a b c : F) := fun a b c => by simp only [ZinbielAlgebraZ43.tensor]; split_ifs <;> simp
  have h := tensorRank_le_card_int_support (fun i j k => ZinbielAlgebraZ43.tensor F i j k - ZinbielAlgebraZ43.tensor F j i k)
    (fun i j k => ZinbielAlgebraZ43.tensor ℤ i j k - ZinbielAlgebraZ43.tensor ℤ j i k)
    (fun a b c hz => by rw [commutator_cast hT a b c, hz, Int.cast_zero])
  exact le_of_eq_of_le (bilinearRank_structAlg_commutator (ZinbielAlgebraZ43.tensor F))
    (h.trans_eq (by decide : _ = 4))

end ZinbielAlgebraZ43.R007075
