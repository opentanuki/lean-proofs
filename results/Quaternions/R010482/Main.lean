import Su2LieAlgebra.R010479.Main
import So3LieAlgebra.R005003.Main

/-! Over every field of characteristic zero, the cross product of pure quaternions has border rank
five. In the standard basis of `F^3` its coordinate tensor is that of the bracket of `so(3)` in the
basis `L_1, L_2, L_3`, the Levi-Civita symbol, whose border rank five is result R005003. -/

namespace Quaternions.R010482

open OpenTanuki Catalogue Module

/-- Let `F` be a field of characteristic zero. Then the coordinate tensor of the cross product of
pure quaternions in the standard basis of `F^3` has border rank five. -/
theorem main (F : Type) [Field F] [CharZero F] :
    borderRank (bilinearTensor (Pi.basisFun F (Fin 3)) (Pi.basisFun F (Fin 3))
      (Pi.basisFun F (Fin 3)) (pureQuaternionCrossProduct F)) = 5 := by
  rw [← Su2LieAlgebra.R010479.so3_tensor,
    show bilinearTensor (So3LieAlgebra.basis F) (So3LieAlgebra.basis F) (So3LieAlgebra.basis F)
      (so3LieBracket F) = So3LieAlgebra.R005002.tensor F from StructAlg.structureTensor_basis]
  exact So3LieAlgebra.R005003.main F

end Quaternions.R010482
