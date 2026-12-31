import Catalogue.RankHelpers.FiniteInstances
import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Standard.BlaeserProduct
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, `14` independent products of `n^3 × n^3` matrices have tensor rank at
least `(5/2) · 14 n^6 - 3 · 14 n^3`, Bläser's bound for a product of `14` matrix algebras of size `n^3`. -/

namespace ProductsOfMatrixAlgebras.R000211
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (35 * n ^ 6 - 42 * n ^ 3) ≤ OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplicationPowerSide ℂ 14 n 3) := by
  have _hn := h_n
  have h := blaeser_tensorRank_simMatMul ℂ 14 (n ^ 3)
  unfold simultaneousMatrixMultiplicationPowerSide simultaneousMatrixMultiplication
  rw [bilinearRank_tensorBilin]
  have e : (n ^ 3) ^ 2 = n ^ 6 := by ring
  rw [e] at h
  omega

end ProductsOfMatrixAlgebras.R000211