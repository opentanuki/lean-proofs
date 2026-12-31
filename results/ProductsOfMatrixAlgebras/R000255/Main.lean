import Catalogue.RankHelpers.FiniteInstances
import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Standard.BlaeserProduct
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, `36` independent products of `n^3 × n^3` matrices have tensor rank at
least `(5/2) · 36 n^6 - 3 · 36 n^3`, Bläser's bound for a product of `36` matrix algebras of size `n^3`. -/

namespace ProductsOfMatrixAlgebras.R000255
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (90 * n ^ 6 - 108 * n ^ 3) ≤ OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplicationPowerSide ℂ 36 n 3) := by
  have _hn := h_n
  have h := blaeser_tensorRank_simMatMul ℂ 36 (n ^ 3)
  unfold simultaneousMatrixMultiplicationPowerSide simultaneousMatrixMultiplication
  rw [bilinearRank_tensorBilin]
  have e : (n ^ 3) ^ 2 = n ^ 6 := by ring
  rw [e] at h
  omega

end ProductsOfMatrixAlgebras.R000255