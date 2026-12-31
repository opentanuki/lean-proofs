import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.SimultaneousProducts
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor

/-! The Alder-Strassen bound for a product of `39` simple algebras of dimension `n^6` gives `39(2 n^6 - 1)`, which is at least `3 · 39 n^6 / 2` for `n ≥ 2`. -/

namespace ProductsOfMatrixAlgebras.R000278
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem ceil_le_natCast {x : ℚ} {t : ℕ} (h : x ≤ (t : ℚ)) : ((⌈x⌉ : ℤ) : ℚ) ≤ ((t : ℕ) : ℚ) := by
  have h' : ⌈x⌉ ≤ (t : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h)
  exact_mod_cast h'

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    ((⌈(((117 : ℚ) * ((n : ℚ) ^ 6)) / (2 : ℚ))⌉ : ℤ) : ℚ) ≤ ((OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplicationPowerSide ℂ 39 n 3) : ℕ) : ℚ) := by
  have h := le_tensorRank_simMatMul ℂ 39 (n ^ 3) (Nat.one_le_pow _ _ (by omega))
  unfold simultaneousMatrixMultiplicationPowerSide simultaneousMatrixMultiplication
  rw [bilinearRank_tensorBilin]
  apply ceil_le_natCast
  have h1 : 1 ≤ 2 * (n ^ 3) ^ 2 := by
    have := Nat.one_le_pow 2 (n ^ 3) (pow_pos (by omega) _)
    omega
  have hq : ((39 * (2 * (n ^ 3) ^ 2 - 1) : ℕ) : ℚ) ≤
      ((tensorRank (Tensor.simMatMul ℂ 39 (n ^ 3)) : ℕ) : ℚ) := by
    exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_sub h1] at hq
  push_cast at hq
  have e : ((n : ℚ) ^ 3) ^ 2 = (n : ℚ) ^ 6 := by ring
  rw [e] at hq
  have h2 : (2 : ℚ) ^ 6 ≤ (n : ℚ) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h_n) _
  norm_num at h2
  linarith

end ProductsOfMatrixAlgebras.R000278