import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.MatMulKoszul

namespace MatrixAlgebras.R002426
open OpenTanuki Catalogue

/-- Integer linear forms on `5 × 5` matrices that restrict the first factor. -/
def forms : Matrix (Fin 3) (Fin (5 * 5)) ℤ :=
  !![0, 0, 1, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0;
      0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, -1, -1, 1, 0, 0, 0, 0, -1, 1, -1, 0, 0;
      0, 0, 0, -1, 0, 1, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 1, -1, 0, 1, 0, 0, 0, 0]

/-- Rows of the Koszul block of one column. -/
def rowsZ : Fin 15 → Fin 3 × Fin 5 :=
  ![(1, 2), (2, 3), (0, 0), (1, 3), (2, 1), (1, 1), (0, 1), (0, 3), (1, 4), (2, 2), (0, 2), (1, 0), (2, 4), (0, 4), (2, 0)]

/-- Columns of the Koszul block of one column. -/
def colsZ : Fin 15 → (Fin 3 × Fin 3) × Fin 5 :=
  ![((1, 2), 3), ((0, 2), 4), ((0, 2), 0), ((1, 2), 0), ((1, 2), 2), ((0, 1), 1), ((0, 1), 2), ((0, 1), 3), ((0, 2), 1), ((0, 1), 0), ((0, 2), 2), ((1, 2), 1), ((1, 2), 4), ((0, 2), 3), ((0, 1), 4)]

/-- The inverse of the selected `15 × 15` submatrix of the block. -/
def inverseZ : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 1, 1, 0, 4, 6, 2, 0, 1, -1, 1, -1, 2, 3, 6;
      0, -2, -1, 0, -7, -10, -3, 0, -1, 1, -2, 2, -3, -4, -10;
      1, -2, -1, -1, -7, -12, -2, 1, 0, 1, -1, 2, -2, -3, -10;
      0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1;
      0, 2, 1, 0, 6, 9, 2, -1, 1, -1, 1, -2, 2, 4, 9;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
      0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0;
      0, -1, 0, 0, -3, -5, -1, 0, 0, 1, -1, 1, -1, -1, -5;
      -1, 2, 1, 0, 8, 12, 2, -1, 1, -1, 2, -2, 3, 4, 11;
      0, 0, 0, 0, 2, 2, 1, 0, 0, 0, 1, 0, 2, 1, 2;
      0, 0, 0, 0, -1, -2, 0, 0, 0, 0, 0, 1, 0, 0, -2;
      0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1;
      0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1;
      0, 0, 0, 0, -1, -1, 0, 0, 0, 0, -1, 0, -1, 0, -1]

theorem block_mul :
    Matrix.of (fun t t' => MatMulKoszul.block forms (rowsZ t) (colsZ t')) * inverseZ = 1 := by
  decide +kernel

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    44 ≤ OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplication R 5 5 6) := by
  have _ := hcard
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  have h := Tensor.le_borderRank_matMul_of_koszul_block R forms rowsZ colsZ inverseZ block_mul 6
  omega

end MatrixAlgebras.R002426