import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.Properties.ZassenhausAlgebras

/-! For every prime `p ≥ 3`, the bracket of the Zassenhaus algebra `W(1; r)` of dimension `p^r` has
tensor rank at least `p^r`. The Lie algebra is simple (`ZassenhausAlgebras.isSimpleLie`), so its
derived algebra is everything and the brackets span the algebra. -/

namespace ZassenhausAlgebras.R007093

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- For every prime `p ≥ 3`, the bracket of the Zassenhaus algebra of dimension `p^r` has tensor
rank at least `p^r`: the algebra is simple, so the brackets span it. -/
theorem main (p r : ℕ) [Fact p.Prime] (hp : 3 ≤ p) {K : Type*} [Field K] [DecidableEq K]
    (e : K ≃ Fin (p ^ r)) (F : Type*) [Field F] [Algebra K F] :
    p ^ r ≤ bilinearRank (zassenhausBracket p r e F) :=
  le_algebraRank_of_isSimpleLie _ _ (ZassenhausAlgebras.isSimpleLie p r hp e F)

end ZassenhausAlgebras.R007093
