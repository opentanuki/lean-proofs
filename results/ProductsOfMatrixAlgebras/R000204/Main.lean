import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Standard.BlaeserProduct
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor

/-! Bläser's bound for a product of `133` matrix algebras of size `n^4`: twice the rank is at least `5 · 133 n^8 - 6 · 133 n^4`. -/

namespace ProductsOfMatrixAlgebras.R000204
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem ceil_le_natCast {x : ℚ} {t : ℕ} (h : x ≤ (t : ℚ)) : ((⌈x⌉ : ℤ) : ℚ) ≤ ((t : ℕ) : ℚ) := by
  have h' : ⌈x⌉ ≤ (t : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h)
  exact_mod_cast h'

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    ((⌈((((665 : ℚ) * ((n : ℚ) ^ 8)) / (2 : ℚ)) - ((399 : ℚ) * ((n : ℚ) ^ 4)))⌉ : ℤ) : ℚ) ≤ ((OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplicationPowerSide ℂ 133 n 4) : ℕ) : ℚ) := by
  have _ := h_n
  have h := blaeser_tensorRank_simMatMul ℂ 133 (n ^ 4)
  unfold simultaneousMatrixMultiplicationPowerSide simultaneousMatrixMultiplication
  rw [bilinearRank_tensorBilin]
  apply ceil_le_natCast
  have hq : ((5 * (133 * (n ^ 4) ^ 2) : ℕ) : ℚ) ≤
      ((2 * tensorRank (Tensor.simMatMul ℂ 133 (n ^ 4)) + 6 * (133 * n ^ 4) : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at hq
  have e : ((n : ℚ) ^ 4) ^ 2 = (n : ℚ) ^ 8 := by ring
  rw [e] at hq
  linarith

end ProductsOfMatrixAlgebras.R000204