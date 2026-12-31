import Catalogue.RankHelpers.FiniteInstances
import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Standard.BlaeserProduct
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, `10` independent products of `n^2 × n^2` matrices have tensor rank at
least `(5/2) · 10 n^4 - 3 · 10 n^2`, Bläser's bound for a product of `10` matrix algebras of size `n^2`. -/

namespace ProductsOfMatrixAlgebras.R000182
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (25 * n ^ 4 - 30 * n ^ 2) ≤ OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplicationPowerSide ℂ 10 n 2) := by
  have _hn := h_n
  have h := blaeser_tensorRank_simMatMul ℂ 10 (n ^ 2)
  unfold simultaneousMatrixMultiplicationPowerSide simultaneousMatrixMultiplication
  rw [bilinearRank_tensorBilin]
  have e : (n ^ 2) ^ 2 = n ^ 4 := by ring
  rw [e] at h
  omega

end ProductsOfMatrixAlgebras.R000182