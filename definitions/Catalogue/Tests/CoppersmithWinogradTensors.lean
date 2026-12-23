import Catalogue.Maps.LittleCoppersmithWinogradTensors
import Catalogue.Maps.SkewLittleCoppersmithWinogradTensors
import Catalogue.Maps.CoppersmithWinogradTensors

/-! Checks of the definitions of M000340, M000341, and M001469 against the records, with values
computed outside Lean from the products `φ` and `ψ` of the records and the formula
`z_k = ∑ i, j, (∏ t, τ_{i_t j_t k_t}) x_i y_j` with tuples in lexicographic order: Kronecker
powers with `N = 1` and `N = 2`, and the record's statement that the little tensor is the
restriction of the big one to the coordinates `0, …, q`. -/

namespace Catalogue.Tests.CoppersmithWinogradTensors

open Catalogue OpenTanuki

/-! The little tensors. -/

example : littleCoppersmithWinogradTensors 2 1 ℤ ![1, 2, 3] ![4, 5, 6] = ![28, 13, 18] := by
  decide

example : littleCoppersmithWinogradTensors 1 2 ℤ ![1, 2, 3, 4] ![5, 6, 7, 8] = ![32, 52, 40, 60] := by
  decide

example : littleCoppersmithWinogradTensors 2 2 ℤ ![1, 2, 3, 4, 5, 6, 7, 8, 9]
    ![2, 3, 4, 5, 6, 7, 8, 9, 10] = ![234, 176, 200, 72, 38, 50, 108, 62, 80] := by
  decide

/-! The skew little tensors. -/

example : skewLittleCoppersmithWinogradTensors 2 1 (by decide) ℤ ![1, 2, 3] ![4, 5, 6] =
    ![-3, 13, 18] := by
  decide

example : skewLittleCoppersmithWinogradTensors 4 1 (by decide) ℤ ![1, 2, 3, 4, 5]
    ![6, 7, 8, 9, 10] = ![-20, 19, 26, 33, 40] := by
  decide

example : skewLittleCoppersmithWinogradTensors 2 2 (by decide) ℤ ![1, 2, 3, 4, 5, 6, 7, 8, 9]
    ![1, 0, 2, 0, 1, 3, -1, 2, 1] = ![-22, -4, -23, 13, 6, 17, 12, 8, 21] := by
  decide

/-! The big tensors. -/

example : coppersmithWinogradTensors 1 1 ℤ ![1, 2, 3] ![4, 5, 6] = ![28, 13, 4] := by
  decide

example : coppersmithWinogradTensors 2 1 ℤ ![1, 2, 3, 4] ![5, 6, 7, 8] = ![61, 16, 22, 5] := by
  decide

example : coppersmithWinogradTensors 1 2 ℤ ![1, 2, 3, 4, 5, 6, 7, 8, 9]
    ![2, 3, 4, 5, 6, 7, 8, 9, 10] = ![210, 111, 42, 77, 38, 13, 16, 7, 2] := by
  decide

/-- The little tensor `T_{cw,3}` is the restriction of `T_{CW,3}` to the coordinates
`0, 1, 2, 3`. -/
example : ∀ i j k : Fin 4, coppersmithWinogradTensor 3 ℤ i.castSucc j.castSucc k.castSucc =
    Tensor.coppersmithWinograd 3 i j k := by
  decide

end Catalogue.Tests.CoppersmithWinogradTensors
