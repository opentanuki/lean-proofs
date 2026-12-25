import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.SimultaneousProducts
import Catalogue.ProductsOfMatrixAlgebras

/-! Over every field, the simultaneous multiplication of `p` pairs of square matrices of side `n^k`
has tensor rank at least `p(2n^(2k) - 1)`, the Alder-Strassen bound for the product of `p` copies of
the simple algebra `M_{n^k}`. -/

namespace ProductsOfMatrixAlgebras.R010072

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the simultaneous multiplication of `p` pairs of square matrices of side
`n ^ k` over `F`, for positive `n`, has tensor rank at least `p * (2 * n ^ (2 * k) - 1)`. -/
theorem main (p n k : ℕ) (hn : 0 < n) (F : Type*) [Field F] :
    p * (2 * n ^ (2 * k) - 1) ≤ bilinearRank (simultaneousMatrixMultiplicationPowerSide F p n k) := by
  rw [simultaneousMatrixMultiplicationPowerSide, simultaneousMatrixMultiplication,
    bilinearRank_tensorBilin]
  have h := le_tensorRank_simMatMul F p (n ^ k) (pow_pos hn k)
  rwa [← pow_mul, mul_comm k 2] at h

end ProductsOfMatrixAlgebras.R010072
