import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.ZinbielAlgebraZ42

/-! Over every field, the commutator `(x, y) ↦ x y - y x` of the Zinbiel algebra `Z^4_2` has tensor
rank at most `2`, the number of pairs of basis elements that do not commute; `decide` counts them
over the integers. -/

namespace ZinbielAlgebraZ42.R007071

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the commutator of `Z^4_2` has tensor rank at most `2`, the number of pairs
of basis elements that do not commute. -/
theorem main (F : Type*) [Field F] : bilinearRank (zinbielZ42Commutator F) ≤ 2 := by
  have hT : ∀ a b c, ZinbielAlgebraZ42.tensor F a b c = (ZinbielAlgebraZ42.tensor ℤ a b c : F) := fun a b c => by simp only [ZinbielAlgebraZ42.tensor]; split_ifs <;> simp
  have h := tensorRank_le_card_int_support (fun i j k => ZinbielAlgebraZ42.tensor F i j k - ZinbielAlgebraZ42.tensor F j i k)
    (fun i j k => ZinbielAlgebraZ42.tensor ℤ i j k - ZinbielAlgebraZ42.tensor ℤ j i k)
    (fun a b c hz => by rw [commutator_cast hT a b c, hz, Int.cast_zero])
  exact le_of_eq_of_le (bilinearRank_structAlg_commutator (ZinbielAlgebraZ42.tensor F))
    (h.trans_eq (by decide : _ = 2))

end ZinbielAlgebraZ42.R007071
