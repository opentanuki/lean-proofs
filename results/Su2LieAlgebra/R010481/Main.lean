import Su2LieAlgebra.R010479.Main
import So3LieAlgebra.R005003.Main

/-! Over every field of characteristic zero, in particular over the real numbers, the bracket of
`su(2)` has border rank five. In the basis `u_1, u_2, u_3` its coordinate tensor is the Levi-Civita
symbol, the structure tensor of `so(3)` in the basis `L_1, L_2, L_3`, whose border rank five is
result R005003. -/

namespace Su2LieAlgebra.R010481

open OpenTanuki Catalogue Module

/-- Let `F` be a field of characteristic zero. Then the coordinate tensor of the bracket of `su(2)`
in the basis `u_1, u_2, u_3` has border rank five. -/
theorem main (F : Type) [Field F] [CharZero F] :
    borderRank (bilinearTensor (Su2LieAlgebra.basis F) (Su2LieAlgebra.basis F)
      (Su2LieAlgebra.basis F) (su2LieBracket F)) = 5 := by
  rw [show bilinearTensor (Su2LieAlgebra.basis F) (Su2LieAlgebra.basis F) (Su2LieAlgebra.basis F)
      (su2LieBracket F) = So3LieAlgebra.R005002.tensor F from StructAlg.structureTensor_basis]
  exact So3LieAlgebra.R005003.main F

end Su2LieAlgebra.R010481
