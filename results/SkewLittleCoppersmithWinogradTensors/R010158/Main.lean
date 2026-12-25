import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.SkewLittleCoppersmithWinogradTensors

/-! Over every commutative ring with the strong rank condition, the `N`-th Kronecker power of the
skew little Coppersmith-Winograd tensor with even parameter `q` has tensor rank at most
`(q+1)^(2N)`, the product of the dimensions `(q+1)^N` of its two inputs. -/

namespace SkewLittleCoppersmithWinogradTensors.R010158

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the `N`-th Kronecker power of
the skew little Coppersmith-Winograd tensor has tensor rank at most `(q + 1) ^ (2 * N)`. -/
theorem main (q N : ℕ) (hq : Even q) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (skewLittleCoppersmithWinogradTensors q N hq R) ≤ (q + 1) ^ (2 * N) :=
  (bilinearRank_pi_le_mul _).trans_eq (by rw [two_mul, pow_add])

end SkewLittleCoppersmithWinogradTensors.R010158
