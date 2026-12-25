import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.SimultaneousProducts
import Catalogue.ProductsOfMatrixAlgebras

/-! Over every field, the simultaneous multiplication of `p` pairs of `q × q` matrices has tensor
rank at least `p(2q^2 - 1)`. It is the multiplication of the product of `p` copies of the simple
algebra `M_q`, and the Alder-Strassen theorem bounds the rank of such a product by the sum of
`2q^2 - 1` over the factors. -/

namespace ProductsOfMatrixAlgebras.R010070

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the simultaneous multiplication of `p` pairs of `q × q` matrices over `F`,
for positive `q`, has tensor rank at least `p * (2 * q ^ 2 - 1)`. -/
theorem main (p q : ℕ) (hq : 0 < q) (F : Type*) [Field F] :
    p * (2 * q ^ 2 - 1) ≤ bilinearRank (simultaneousMatrixMultiplication F p q) := by
  rw [simultaneousMatrixMultiplication, bilinearRank_tensorBilin]
  exact le_tensorRank_simMatMul F p q hq

end ProductsOfMatrixAlgebras.R010070
