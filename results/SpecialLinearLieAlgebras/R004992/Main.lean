import SpecialLinearLieAlgebras.R004991.Main

/-! Over every field of characteristic other than two, the bracket of `𝔰𝔩₄` has border
rank at least twenty-three. -/

namespace SpecialLinearLieAlgebras.R004992

open OpenTanuki

/-- Over every field of characteristic other than two, the border rank is at least
twenty-three. -/
theorem main (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    23 ≤ borderRank (Tensor.structureConstants (R := F) SpecialLinearLieAlgebras.R004991.c) :=
  SpecialLinearLieAlgebras.R004991.le_borderRank F h2

end SpecialLinearLieAlgebras.R004992
