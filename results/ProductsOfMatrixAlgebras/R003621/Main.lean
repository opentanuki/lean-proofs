import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Rat.Floor
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Standard.BlaeserProduct

namespace ProductsOfMatrixAlgebras.R003621
open OpenTanuki Catalogue

/-! Bläser's bound for `p` products of `q × q` matrices: twice the rank is at least
`5 p q^2 - 6 p q`. -/

open OpenTanuki.Phase1 in
theorem ceil_le_natCast {x : ℚ} {t : ℕ} (h : x ≤ (t : ℚ)) : ((⌈x⌉ : ℤ) : ℚ) ≤ ((t : ℕ) : ℚ) := by
  have h' : ⌈x⌉ ≤ (t : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h)
  exact_mod_cast h'

theorem main (R : Type) [Field R] (p q : ℕ) :
    ((⌈(((((5 : ℚ) * (p : ℚ)) * ((q : ℚ) ^ 2)) / (2 : ℚ)) - (((3 : ℚ) * (p : ℚ)) * (q : ℚ)))⌉ : ℤ) : ℚ) ≤ ((OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplication R p q) : ℕ) : ℚ) := by
  have h := blaeser_tensorRank_simMatMul R p q
  unfold simultaneousMatrixMultiplication
  rw [OpenTanuki.Phase1.bilinearRank_tensorBilin]
  apply ceil_le_natCast
  have hq : ((5 * (p * q ^ 2) : ℕ) : ℚ) ≤
      ((2 * tensorRank (Tensor.simMatMul R p q) + 6 * (p * q) : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at hq
  linarith

end ProductsOfMatrixAlgebras.R003621