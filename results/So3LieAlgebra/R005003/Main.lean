import So3LieAlgebra.R005002.Main
import OpenTanuki.Border.Transform

/-! Over every field of characteristic zero, in particular over the real numbers, the bracket of
`so(3)` in the basis `L_1, L_2, L_3` has border rank five: the signed change of basis of result
R005002 preserves border rank, and the bounds of result R004480 transfer. -/

namespace So3LieAlgebra.R005003

open OpenTanuki So3LieAlgebra.R005002

/-- Over every field of characteristic zero, the border rank is five. -/
theorem main (F : Type) [Field F] [CharZero F] : borderRank (tensor F) = 5 := by
  have back : (tensor F).transform (change F) (change F) (change F) =
      Tensor.structureConstants (R := F) OrthogonalLieAlgebras.R004480.c := by
    rw [tensor_eq, Tensor.transform_transform, change_mul_change, Tensor.transform_one]
  apply le_antisymm
  · rw [tensor_eq]
    exact (borderRank_transform_le _ _ _ _).trans ((borderRank_le_tensorRank _).trans
      (OrthogonalLieAlgebras.R004480.rank_le F (isUnit_iff_ne_zero.mpr two_ne_zero)))
  · calc 5 ≤ borderRank (Tensor.structureConstants (R := F) OrthogonalLieAlgebras.R004480.c) :=
          OrthogonalLieAlgebras.R004480.le_borderRank F
      _ = borderRank ((tensor F).transform (change F) (change F) (change F)) := by rw [back]
      _ ≤ borderRank (tensor F) := borderRank_transform_le _ _ _ _

/-- Over the real numbers, the border rank is five. -/
theorem main_real : borderRank (tensor ℝ) = 5 := main ℝ

end So3LieAlgebra.R005003
