import Catalogue.RankHelpers.FiniteInstances
import Catalogue.JordanSuperalgebrasDt
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Border.Flattening
import OpenTanuki.Tensor.Slices
import OpenTanuki.Tensor.FieldChange
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the Jordan superalgebra `D_t` has tensor rank at
least `6` for every `t`. Drop the coordinate of `e_2` in the product, the only one that involves
`t`; twice the remaining structure constants are integers, and the Koszul flattening of the third
mode of this `4 × 4 × 3` tensor has a nonsingular `11 × 11` minor with an integer inverse up to the
factor `-64`. So the border rank of the restricted tensor is at least `11/2`, and the rank of
`D_t` is at least `6`. -/

namespace JordanSuperalgebrasDt.R004200
open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Twice the structure constants of `D_t` with the coordinate of `e_2` in the product dropped. -/
def table : Tensor 4 4 3 ℤ :=
  ![![![2, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, 1, 0], ![0, 1, 0], ![0, 0, 0], ![2, 0, 0]],
    ![![0, 0, 1], ![0, 0, 1], ![-2, 0, 0], ![0, 0, 0]]]

/-- The projection of the product onto the coordinates of `e_1, z, w`. -/
def drop : Matrix (Fin 3) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem table_eq [Invertible (2 : ℂ)] (t : ℂ) : (fun a b c => (table a b c : ℂ)) =
    Tensor.mapThird drop ((2 : ℂ) • (JordanSuperalgebrasDt.tensor ℂ t : Tensor 4 4 4 ℂ)) := by
  funext a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Tensor.mapThird, drop, table, JordanSuperalgebrasDt.tensor, Fin.sum_univ_four]

theorem main [Invertible (2 : ℂ)] (t : ℂ) :
    6 ≤ OpenTanuki.bilinearRank (Catalogue.jordanSuperalgebraDtMultiplication ℂ t) := by
  rw [show OpenTanuki.bilinearRank (Catalogue.jordanSuperalgebraDtMultiplication ℂ t) =
    tensorRank (JordanSuperalgebrasDt.tensor ℂ t) from algebraRank_structAlg _]
  have h := NaturalFlattening.koszulThird.le_borderRank_of_int_mul_eq_smul_one (F := ℂ) table
    ![(0, 0), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3)]
    ![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 1), 3), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((0, 2), 3), ((1, 2), 1), ((1, 2), 2), ((1, 2), 3)]
    !![0, 0, 0, 32, -32, 0, 0, 0, 0, 0, 0;
      0, -64, 0, -32, 32, 0, 0, 0, 0, 0, 0;
      -32, 0, 0, 0, 0, 0, -16, 0, 0, -16, 0;
      0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 32, -32, 0, 0;
      0, 0, -64, 0, 0, 0, 0, -32, 32, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -32;
      -32, 0, 0, 0, 0, 0, 16, 0, 0, 16, 0;
      64, 0, 0, 0, 0, 0, -32, 0, 0, 32, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0;
      0, 0, 0, 0, -64, 0, 0, 0, 0, 0, 0]
    (d := -64) (by decide +kernel) (by norm_num)
  have hb := borderRank_le_tensorRank (fun a b c => (table a b c : ℂ))
  rw [table_eq t] at hb h
  have hm := tensorRank_mapThird_le drop ((2 : ℂ) • (JordanSuperalgebrasDt.tensor ℂ t : Tensor 4 4 4 ℂ))
  rw [tensorRank_smul_eq (by norm_num)] at hm
  have h2 : 11 ≤ 2 * borderRank (Tensor.mapThird drop
      ((2 : ℂ) • (JordanSuperalgebrasDt.tensor ℂ t : Tensor 4 4 4 ℂ))) := by simpa using h
  omega

end JordanSuperalgebrasDt.R004200