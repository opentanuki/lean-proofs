import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.SimultaneousProducts

/-! Over every field, `p` independent products of `q × q` matrices have tensor rank at least
`p(2q² - 1)`, the Alder-Strassen bound for a product of `p` simple algebras. -/

namespace ProductsOfMatrixAlgebras.R003620
open OpenTanuki OpenTanuki.Phase1 Catalogue

theorem main (R : Type) [Field R] (p q : ℕ) :
    (2 * p * q ^ 2 - p) ≤ OpenTanuki.bilinearRank (Catalogue.simultaneousMatrixMultiplication R p q) := by
  unfold simultaneousMatrixMultiplication
  rw [bilinearRank_tensorBilin]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have h := le_tensorRank_simMatMul R p q hq
    calc 2 * p * q ^ 2 - p = p * (2 * q ^ 2 - 1) := by
          rw [Nat.mul_sub, mul_one]; ring_nf
      _ ≤ _ := h

end ProductsOfMatrixAlgebras.R003620