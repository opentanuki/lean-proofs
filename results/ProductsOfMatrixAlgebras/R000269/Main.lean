import Catalogue.RankHelpers.FiniteInstances
import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Standard.BlaeserProduct
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, `38` independent products of `n^4 × n^4` matrices have tensor rank at
least `(5/2) · 38 n^8 - 3 · 38 n^4`, Bläser's bound for a product of `38` matrix algebras of size `n^4`. -/

namespace ProductsOfMatrixAlgebras.R000269
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (95 * n ^ 8 - 114 * n ^ 4) ≤ OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplicationPowerSide ℂ 38 n 4) := by
  have _hn := h_n
  have h := blaeser_tensorRank_simMatMul ℂ 38 (n ^ 4)
  unfold simultaneousMatrixMultiplicationPowerSide simultaneousMatrixMultiplication
  rw [bilinearRank_tensorBilin]
  have e : (n ^ 4) ^ 2 = n ^ 8 := by ring
  rw [e] at h
  omega

end ProductsOfMatrixAlgebras.R000269