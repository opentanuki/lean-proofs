import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.LittleCoppersmithWinogradTensors

/-! Over every commutative ring with the strong rank condition, the `N`-th Kronecker power of the
little Coppersmith-Winograd tensor with parameter `q` has tensor rank at most `(q+1)^(2N)`, the
product of the dimensions `(q+1)^N` of its two inputs. -/

namespace LittleCoppersmithWinogradTensors.R010157

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the `N`-th Kronecker power of
the little Coppersmith-Winograd tensor has tensor rank at most `(q + 1) ^ (2 * N)`. -/
theorem main (q N : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (littleCoppersmithWinogradTensors q N R) ≤ (q + 1) ^ (2 * N) :=
  (bilinearRank_pi_le_mul _).trans_eq (by rw [two_mul, pow_add])

end LittleCoppersmithWinogradTensors.R010157
