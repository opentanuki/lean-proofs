import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.ZinbielAlgebraZ42

/-! Over every field, the commutator `(x, y) ↦ x y - y x` of the Zinbiel algebra `Z^4_2` has tensor
rank at least `2`. the only nonzero commutators of basis elements are `[e_1, e_3] = -e_4` and `[e_3,
e_1] = e_4`, so the commutators with `e_1` and `e_3` are linearly independent. -/

namespace ZinbielAlgebraZ42.R007070

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the commutator of `Z^4_2` has tensor rank at least `2`: the only nonzero
commutators of basis elements are `[e_1, e_3] = -e_4` and `[e_3, e_1] = e_4`, so the commutators
with `e_1` and `e_3` are linearly independent. -/
theorem main (F : Type*) [Field F] : 2 ≤ bilinearRank (zinbielZ42Commutator F) := by
  have h := le_tensorRank_of_int_first (fun i j k => ZinbielAlgebraZ42.tensor F i j k - ZinbielAlgebraZ42.tensor F j i k)
    (fun i j k => ZinbielAlgebraZ42.tensor ℤ i j k - ZinbielAlgebraZ42.tensor ℤ j i k) (commutator_cast (fun a b c => by simp only [ZinbielAlgebraZ42.tensor]; split_ifs <;> simp))
    ![2, 0] ![(0, 3), (2, 3)] (by decide) (by decide)
  exact h.trans_eq (bilinearRank_structAlg_commutator (ZinbielAlgebraZ42.tensor F)).symm

end ZinbielAlgebraZ42.R007070
