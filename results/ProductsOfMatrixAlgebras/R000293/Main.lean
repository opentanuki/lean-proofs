import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Standard.BlaeserProduct
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor

/-! Bläser's bound for a product of `7` matrix algebras of size `n^2`: twice the rank is at least `5 · 7 n^4 - 6 · 7 n^2`. -/

namespace ProductsOfMatrixAlgebras.R000293
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem ceil_le_natCast {x : ℚ} {t : ℕ} (h : x ≤ (t : ℚ)) : ((⌈x⌉ : ℤ) : ℚ) ≤ ((t : ℕ) : ℚ) := by
  have h' : ⌈x⌉ ≤ (t : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h)
  exact_mod_cast h'

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    ((⌈((((35 : ℚ) * ((n : ℚ) ^ 4)) / (2 : ℚ)) - ((21 : ℚ) * ((n : ℚ) ^ 2)))⌉ : ℤ) : ℚ) ≤ ((OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplicationPowerSide ℂ 7 n 2) : ℕ) : ℚ) := by
  have _ := h_n
  have h := blaeser_tensorRank_simMatMul ℂ 7 (n ^ 2)
  unfold simultaneousMatrixMultiplicationPowerSide simultaneousMatrixMultiplication
  rw [bilinearRank_tensorBilin]
  apply ceil_le_natCast
  have hq : ((5 * (7 * (n ^ 2) ^ 2) : ℕ) : ℚ) ≤
      ((2 * tensorRank (Tensor.simMatMul ℂ 7 (n ^ 2)) + 6 * (7 * n ^ 2) : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at hq
  have e : ((n : ℚ) ^ 2) ^ 2 = (n : ℚ) ^ 4 := by ring
  rw [e] at hq
  linarith

end ProductsOfMatrixAlgebras.R000293