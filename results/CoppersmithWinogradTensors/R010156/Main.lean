import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.CoppersmithWinogradTensors

/-! Over every commutative ring with the strong rank condition, the `N`-th Kronecker power of the
Coppersmith-Winograd tensor with parameter `q` has tensor rank at most `(q+2)^(2N)`, the product of
the dimensions `(q+2)^N` of its two inputs. -/

namespace CoppersmithWinogradTensors.R010156

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the `N`-th Kronecker power of
the Coppersmith-Winograd tensor has tensor rank at most `(q + 2) ^ (2 * N)`. -/
theorem main (q N : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (coppersmithWinogradTensors q N R) ≤ (q + 2) ^ (2 * N) :=
  (bilinearRank_pi_le_mul _).trans_eq (by rw [two_mul, pow_add])

end CoppersmithWinogradTensors.R010156
