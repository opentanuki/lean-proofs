import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.SimultaneousProducts
import OpenTanuki.Algebra.Product
import OpenTanuki.Standard.Strassen

/-! Over every field, `p` independent products of `2 × 2` matrices have tensor rank `7p`. Strassen's
seven products for each pair give the upper bound, and the Alder-Strassen bound for the product of
`p` copies of the simple algebra `M₂(F)` gives `p (2 · 4 - 1)`. -/

namespace ProductsOfMatrixAlgebras.R003622
open OpenTanuki Catalogue Module

theorem main (R : Type) [Field R] (p : ℕ) :
    OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplication R p 2) = (7 * p) := by
  rw [Catalogue.simultaneousMatrixMultiplication, Phase1.bilinearRank_tensorBilin]
  apply le_antisymm
  · rw [← algebraRank_pi_matrix_eq R p 2]
    refine (algebraRank_pi_le (R := R) (fun _ : Fin p => Matrix (Fin 2) (Fin 2) R)).trans ?_
    have hm : algebraRank R (Matrix (Fin 2) (Fin 2) R) ≤ 7 := by
      rw [algebraRank_eq ((Matrix.stdBasis R (Fin 2) (Fin 2)).reindex finProdFinEquiv),
        structureTensor_matrix]
      exact tensorRank_matMul_two_le
    calc ∑ _ : Fin p, algebraRank R (Matrix (Fin 2) (Fin 2) R)
        ≤ ∑ _ : Fin p, 7 := Finset.sum_le_sum fun _ _ => hm
      _ = 7 * p := by simp [mul_comm]
  · have h := le_tensorRank_simMatMul R p 2 (by norm_num)
    norm_num at h
    omega

end ProductsOfMatrixAlgebras.R003622