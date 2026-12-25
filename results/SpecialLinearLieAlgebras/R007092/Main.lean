import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.Properties.SpecialLinearLieAlgebras

/-! Over every field in which `2` and `n` are nonzero, the bracket of `sl_n(F)` with `n ≥ 2` has
tensor rank at least its dimension `n^2 - 1`. The Lie algebra is simple
(`SpecialLinearLieAlgebras.isSimpleLie`), so its derived algebra, a nonzero ideal, is everything,
and the brackets span the algebra. -/

namespace SpecialLinearLieAlgebras.R007092

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` in which `2` and `n` are nonzero, the bracket of `sl_n(F)` with `n ≥ 2` has
tensor rank at least `n^2 - 1`: the algebra is simple, so the brackets span it. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) (hnF : (n : F) ≠ 0) :
    n * n - 1 ≤ bilinearRank (specialLinearLieBracket n F) :=
  le_algebraRank_of_isSimpleLie _ _ (SpecialLinearLieAlgebras.isSimpleLie n hn F h2 hnF)

end SpecialLinearLieAlgebras.R007092
