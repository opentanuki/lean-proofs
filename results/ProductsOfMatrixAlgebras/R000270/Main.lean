import Mathlib.Basic.Complex.Basic
import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.SimultaneousProducts

/-! Over the complex numbers, `38` independent products of `n^4 × n^4` matrices have tensor rank at
least `38(2n^8 - 1)` by the Alder-Strassen bound for a product of `38` simple algebras, and
`57n^8 ≤ 38(2n^8 - 1)` for `n ≥ 2`. -/

namespace ProductsOfMatrixAlgebras.R000270
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (57 * n ^ 8) ≤ OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplicationPowerSide ℂ 38 n 4) := by
  unfold simultaneousMatrixMultiplicationPowerSide simultaneousMatrixMultiplication
  rw [bilinearRank_tensorBilin]
  have h := le_tensorRank_simMatMul ℂ 38 (n ^ 4) (Nat.one_le_pow _ _ (by omega))
  rw [← pow_mul] at h
  have hn : 2 ^ 8 ≤ n ^ 8 := Nat.pow_le_pow_left h_n _
  generalize n ^ 8 = m at h hn ⊢
  norm_num at hn
  omega

end ProductsOfMatrixAlgebras.R000270