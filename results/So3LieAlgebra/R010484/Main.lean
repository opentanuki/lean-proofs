import Su2LieAlgebra.R010479.Main

/-! Over every field, the bracket of `so(3)` in the basis `L_1, L_2, L_3` and the cross product of
pure quaternions have the same coordinate tensor, so they have the same tensor rank, and the tensor
rank five of the cross product in result R000033 is that of the bracket. -/

namespace So3LieAlgebra.R010484

open OpenTanuki Catalogue Module

/-- Let `F` be a field. Then the bracket of `so(3)_F` and the cross product of pure quaternions over
`F` have the same tensor rank. -/
theorem main (F : Type*) [Field F] :
    bilinearRank (so3LieBracket F) = bilinearRank (pureQuaternionCrossProduct F) :=
  Su2LieAlgebra.R010479.so3_bilinearRank F

end So3LieAlgebra.R010484
