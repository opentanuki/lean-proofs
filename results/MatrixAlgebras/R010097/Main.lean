import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.MatrixProductsWithARowSwappedFactor

/-! Over every commutative ring with the strong rank condition, the pair of products `(AB, AB')` of
a `2 × 2` matrix `A` and a `2 × m` matrix `B`, where `B'` is `B` with its rows exchanged, has tensor
rank at most `8m`, the product of the dimensions `4` and `2m` of the two inputs. -/

namespace MatrixAlgebras.R010097

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the pair of products `(AB, AB')`
has tensor rank at most `8 * m`. -/
theorem main (m : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (matrixProductsWithARowSwappedFactor R m) ≤ 8 * m :=
  (bilinearRank_pi_le_mul _).trans_eq (by ring)

end MatrixAlgebras.R010097
