import Catalogue.Maps.TwoStepNilpotentBilinearMultiplication
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definition of M001002 (Multiplication of the two-step nilpotent algebras of a
bilinear map) with values computed outside Lean from the record's formula `z = (0, β(u, u'))`,
`β(e_i, e_j) = ∑ k, b_{ijk} f_k`: the tensor and a product for `r = s = 2`. -/

namespace Catalogue.Tests.TwoStepNilpotentBilinearMultiplication

open Catalogue OpenTanuki

/-- The structure constants `b_{ijk}` with `r = s = 2` used below. -/
def b : Fin 2 → Fin 2 → Fin 2 → ℤ := fun i j k => ![![![1, 2], ![0, 3]], ![![-1, 0], ![2, 1]]] i j k

/-- The tensor has the entries `c_{i, j, r+k} = b_{ijk}` and no others. -/
example : ∀ i j k : Fin 4, twoStepNilpotentBilinearTensor 2 2 b i j k =
    tableEntry [(0, 0, 2, 1), (0, 0, 3, 2), (0, 1, 3, 3), (1, 0, 2, -1), (1, 1, 2, 2), (1, 1, 3, 1)] i j k := by
  decide

/-- The product of `x = (1, -2, 3, 5)` and `y = (2, 5, -1, 3)` is `(0, β(u, u'))`. -/
example : twoStepNilpotentBilinearMultiplication 2 2 ℤ b ![1, -2, 3, 5] ![2, 5, -1, 3] = ![0, 0, -14, 9] := by
  decide

end Catalogue.Tests.TwoStepNilpotentBilinearMultiplication
