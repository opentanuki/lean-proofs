import Catalogue.JordanSuperalgebrasDt
import Catalogue.RankHelpers.NonassociativeBounds
import Mathlib.Analysis.Complex.Basic

/-! Over the complex numbers, multiplication in the Jordan superalgebra `D_t` has tensor rank at most `8`.
In the basis `e_1, e_2, z, w` the coordinates of the product are `x_0 y_0 + (x_2 y_3 - x_3 y_2)`,
`x_1 y_1 + t (x_2 y_3 - x_3 y_2)`, `((x_0 + x_1) y_2 + x_2 (y_0 + y_1)) / 2` and
`((x_0 + x_1) y_3 + x_3 (y_0 + y_1)) / 2`, so the eight products `x_0 y_0`, `x_1 y_1`, `x_2 y_3`, `x_3 y_2`,
`(x_0 + x_1) y_2`, `x_2 (y_0 + y_1)`, `(x_0 + x_1) y_3` and `x_3 (y_0 + y_1)` suffice. -/

namespace JordanSuperalgebrasDt.R004201
open OpenTanuki OpenTanuki.Phase1 Catalogue

set_option maxHeartbeats 4000000 in
theorem main [Invertible (2 : ℂ)] (t : ℂ) :
    OpenTanuki.bilinearRank (Catalogue.jordanSuperalgebraDtMultiplication ℂ t) ≤ 8 := by
  have e : OpenTanuki.bilinearRank (Catalogue.jordanSuperalgebraDtMultiplication ℂ t) =
      tensorRank (JordanSuperalgebrasDt.tensor ℂ t) := algebraRank_structAlg _
  rw [e]
  exact tensorRank_le
    { a := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 0], ![0, 0, 1, 0],
        ![1, 1, 0, 0], ![0, 0, 0, 1]]
      b := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 1, 0], ![1, 1, 0, 0],
        ![0, 0, 0, 1], ![1, 1, 0, 0]]
      c := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, t, 0, 0], ![-1, -t, 0, 0], ![0, 0, ⅟2, 0], ![0, 0, ⅟2, 0],
        ![0, 0, 0, ⅟2], ![0, 0, 0, ⅟2]]
      coefficients := by
        intro i j o
        fin_cases i <;> fin_cases j <;> fin_cases o <;>
          simp [JordanSuperalgebrasDt.tensor, Fin.sum_univ_succ] }

end JordanSuperalgebrasDt.R004201