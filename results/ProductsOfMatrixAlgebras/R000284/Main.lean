import Catalogue.RankHelpers.FiniteInstances
import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Standard.BlaeserProduct
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, `6` independent products of `n^2 × n^2` matrices have tensor rank at
least `(5/2) · 6 n^4 - 3 · 6 n^2`, Bläser's bound for a product of `6` matrix algebras of size `n^2`. -/

namespace ProductsOfMatrixAlgebras.R000284
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (15 * n ^ 4 - 18 * n ^ 2) ≤ OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplicationPowerSide ℂ 6 n 2) := by
  have _hn := h_n
  have h := blaeser_tensorRank_simMatMul ℂ 6 (n ^ 2)
  unfold simultaneousMatrixMultiplicationPowerSide simultaneousMatrixMultiplication
  rw [bilinearRank_tensorBilin]
  have e : (n ^ 2) ^ 2 = n ^ 4 := by ring
  rw [e] at h
  omega

end ProductsOfMatrixAlgebras.R000284