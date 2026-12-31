import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Standard.BlaeserProduct
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor

/-! Bläser's bound for a product of `39` matrix algebras of size `n^3`: twice the rank is at least `5 · 39 n^6 - 6 · 39 n^3`. -/

namespace ProductsOfMatrixAlgebras.R000277
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem ceil_le_natCast {x : ℚ} {t : ℕ} (h : x ≤ (t : ℚ)) : ((⌈x⌉ : ℤ) : ℚ) ≤ ((t : ℕ) : ℚ) := by
  have h' : ⌈x⌉ ≤ (t : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h)
  exact_mod_cast h'

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    ((⌈((((195 : ℚ) * ((n : ℚ) ^ 6)) / (2 : ℚ)) - ((117 : ℚ) * ((n : ℚ) ^ 3)))⌉ : ℤ) : ℚ) ≤ ((OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplicationPowerSide ℂ 39 n 3) : ℕ) : ℚ) := by
  have _ := h_n
  have h := blaeser_tensorRank_simMatMul ℂ 39 (n ^ 3)
  unfold simultaneousMatrixMultiplicationPowerSide simultaneousMatrixMultiplication
  rw [bilinearRank_tensorBilin]
  apply ceil_le_natCast
  have hq : ((5 * (39 * (n ^ 3) ^ 2) : ℕ) : ℚ) ≤
      ((2 * tensorRank (Tensor.simMatMul ℂ 39 (n ^ 3)) + 6 * (39 * n ^ 3) : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at hq
  have e : ((n : ℚ) ^ 3) ^ 2 = (n : ℚ) ^ 6 := by ring
  rw [e] at hq
  linarith

end ProductsOfMatrixAlgebras.R000277