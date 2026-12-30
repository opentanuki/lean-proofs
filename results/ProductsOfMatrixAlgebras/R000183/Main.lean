import Mathlib.Basic.Complex.Basic
import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.SimultaneousProducts

/-! Over the complex numbers, `10` independent products of `n^2 × n^2` matrices have tensor rank at
least `10(2n^4 - 1)` by the Alder-Strassen bound for a product of `10` simple algebras, and
`15n^4 ≤ 10(2n^4 - 1)` for `n ≥ 2`. -/

namespace ProductsOfMatrixAlgebras.R000183
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (15 * n ^ 4) ≤ OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplicationPowerSide ℂ 10 n 2) := by
  unfold simultaneousMatrixMultiplicationPowerSide simultaneousMatrixMultiplication
  rw [bilinearRank_tensorBilin]
  have h := le_tensorRank_simMatMul ℂ 10 (n ^ 2) (Nat.one_le_pow _ _ (by omega))
  rw [← pow_mul] at h
  have hn : 2 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left h_n _
  generalize n ^ 4 = m at h hn ⊢
  norm_num at hn
  omega

end ProductsOfMatrixAlgebras.R000183