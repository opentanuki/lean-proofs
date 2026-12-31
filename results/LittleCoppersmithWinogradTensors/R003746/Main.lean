import Catalogue.Maps.LittleCoppersmithWinogradTensors
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Standard.CoppersmithWinograd
import OpenTanuki.Tensor.Power
import Mathlib.Basic.Complex.Basic

/-! The `N`-th Kronecker power of the little Coppersmith-Winograd tensor on `ℂ^{q+1}` has border
rank at most `(q + 2)^N`. The little Coppersmith-Winograd tensor has a polynomial degeneration with
`q + 2` terms (Coppersmith and Winograd 1990), and polynomial degenerations multiply under
Kronecker products. -/

namespace LittleCoppersmithWinogradTensors.R003746
open OpenTanuki Catalogue

theorem hpd_pow (q : ℕ) : ∀ N : ℕ, HasPolynomialDegeneration
    ((Tensor.coppersmithWinograd q : Tensor (q + 1) (q + 1) (q + 1) ℂ).kronPow N) ((q + 2) ^ N)
  | 0 => by
    rw [Tensor.kronPow_zero]
    exact HasPolynomialDegeneration.of_decomposition (Decomposition.unit 1)
  | N + 1 => by
    rw [Tensor.kronPow_succ]
    exact (hpd_pow q N).kron (coppersmithWinograd_hasPolynomialDegeneration ℂ q)

theorem main (q N : ℕ) (h_q : 2 ≤ q) (h_N : 2 ≤ N) :
    OpenTanuki.bilinearBorderRank (Catalogue.littleCoppersmithWinogradTensors q N ℂ) ≤ ((q + 2) ^ N) := by
  have _ := h_q
  have _ := h_N
  refine (OpenTanuki.Phase1.bilinearBorderRank_tensorBilin _).trans_le ?_
  exact (hpd_pow q N).borderRank_le

end LittleCoppersmithWinogradTensors.R003746