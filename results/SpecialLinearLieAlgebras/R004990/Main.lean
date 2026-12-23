import SpecialLinearLieAlgebras.R004989.Main

/-! Over every field of characteristic other than two or three, the bracket of `𝔰𝔩₃` has border
rank at least twelve. -/

namespace SpecialLinearLieAlgebras.R004990

open OpenTanuki

/-- Over every field of characteristic other than two or three, the border rank is at least
twelve. -/
theorem main (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    12 ≤ borderRank (Tensor.structureConstants (R := F) SpecialLinearLieAlgebras.R004989.c) :=
  SpecialLinearLieAlgebras.R004989.le_borderRank F h2 h3

end SpecialLinearLieAlgebras.R004990
