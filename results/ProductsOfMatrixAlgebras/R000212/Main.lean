import Mathlib.Basic.Complex.Basic
import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.SimultaneousProducts

/-! Over the complex numbers, `14` independent products of `n^3 × n^3` matrices have tensor rank at
least `14(2n^6 - 1)` by the Alder-Strassen bound for a product of `14` simple algebras, and
`21n^6 ≤ 14(2n^6 - 1)` for `n ≥ 2`. -/

namespace ProductsOfMatrixAlgebras.R000212
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (21 * n ^ 6) ≤ OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplicationPowerSide ℂ 14 n 3) := by
  unfold simultaneousMatrixMultiplicationPowerSide simultaneousMatrixMultiplication
  rw [bilinearRank_tensorBilin]
  have h := le_tensorRank_simMatMul ℂ 14 (n ^ 3) (Nat.one_le_pow _ _ (by omega))
  rw [← pow_mul] at h
  have hn : 2 ^ 6 ≤ n ^ 6 := Nat.pow_le_pow_left h_n _
  generalize n ^ 6 = m at h hn ⊢
  norm_num at hn
  omega

end ProductsOfMatrixAlgebras.R000212