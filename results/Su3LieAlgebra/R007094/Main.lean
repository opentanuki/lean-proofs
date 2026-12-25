import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.Properties.Su3LieAlgebra

/-! Over the real numbers, the bracket of `su(3)` has tensor rank at least its dimension `8`. The
Lie algebra is simple (`Su3LieAlgebra.isSimpleLie`), so its derived algebra is everything and the
brackets span the algebra. -/

namespace Su3LieAlgebra.R007094

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over the real numbers, the bracket of `su(3)` has tensor rank at least `8`: the algebra is
simple, so the brackets span it. -/
theorem main : 8 ≤ bilinearRank su3LieBracket :=
  le_algebraRank_of_isSimpleLie _ _ Su3LieAlgebra.isSimpleLie

end Su3LieAlgebra.R007094
