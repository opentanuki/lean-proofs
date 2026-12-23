import Catalogue.Maps.TwoCrossProductsWithACommonVector

/-! Checks of the map of two cross products with a common vector against the record M000219: the
value at a sample point, computed outside Lean from the record's formula, and the record's matrix
form `[u]_× (v w)` with `[u]_× := (0, -u₃, u₂; u₃, 0, -u₁; -u₂, u₁, 0)`. -/

namespace Catalogue.Tests.TwoCrossProductsWithACommonVector

open Catalogue Matrix

example : twoCrossProductsWithACommonVector ℤ ![1, 2, 3] ![4, 5, 6, -1, 0, 2] =
    ![-3, 6, -3, 4, -5, 2] := by
  decide

example (R : Type*) [CommRing R] (u : Fin 3 → R) (vw : Fin 6 → R) :
    twoCrossProductsWithACommonVector R u vw =
      let M : Matrix (Fin 3) (Fin 3) R := !![0, -u 2, u 1; u 2, 0, -u 0; -u 1, u 0, 0]
      let a := M.mulVec ![vw 0, vw 1, vw 2]
      let b := M.mulVec ![vw 3, vw 4, vw 5]
      ![a 0, a 1, a 2, b 0, b 1, b 2] := by
  funext k
  fin_cases k <;>
    simp [twoCrossProductsWithACommonVector, cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

end Catalogue.Tests.TwoCrossProductsWithACommonVector
