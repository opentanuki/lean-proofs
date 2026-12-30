import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.MatMulKoszul

namespace MatrixAlgebras.R002134
open OpenTanuki Catalogue

/-- Integer linear forms on `3 × 4` matrices that restrict the first factor. -/
def forms : Matrix (Fin 4) (Fin (3 * 4)) ℤ :=
  !![1, 0, 1, 0, 0, 0, 0, 0, 1, -1, 1, 0;
      -1, 0, 0, 0, 1, 0, -1, 0, -1, -1, 0, 1;
      1, 1, 0, 1, 0, 0, 1, 0, -1, 0, 0, -1;
      0, 1, -1, 1, 0, -1, 0, -1, 0, 0, 1, 0]

/-- Rows of the Koszul block of one column. -/
def rowsZ : Fin 15 → Fin 4 × Fin 4 :=
  ![(0, 0), (1, 0), (2, 2), (0, 1), (2, 3), (3, 2), (3, 3), (1, 1), (0, 2), (3, 0), (2, 0), (2, 1), (1, 3), (1, 2), (3, 1)]

/-- Columns of the Koszul block of one column. -/
def colsZ : Fin 15 → (Fin 4 × Fin 4) × Fin 3 :=
  ![((0, 2), 0), ((1, 2), 0), ((2, 3), 0), ((0, 1), 1), ((2, 3), 1), ((0, 3), 1), ((2, 3), 2), ((0, 1), 0), ((0, 3), 0), ((1, 2), 1), ((0, 1), 2), ((0, 2), 2), ((1, 3), 1), ((1, 3), 2), ((1, 2), 2)]

/-- The inverse of the selected `15 × 15` submatrix of the block. -/
def inverseZ : Matrix (Fin 15) (Fin 15) ℤ :=
  !![9, 23, 20, 0, -7, -10, -21, 0, 9, 1, -12, 17, -11, -32, 10;
      8, 22, 19, 0, -7, -9, -20, 0, 8, 1, -11, 16, -10, -30, 9;
      5, 14, 12, 0, -4, -6, -13, 0, 5, 1, -7, 10, -7, -19, 5;
      -3, -8, -7, 0, 2, 4, 7, 0, -4, 0, 4, -6, 4, 11, -4;
      4, 12, 10, 0, -4, -5, -11, 0, 4, 1, -6, 8, -6, -16, 4;
      13, 33, 29, -1, -10, -15, -30, -1, 13, 1, -17, 25, -15, -46, 15;
      10, 28, 24, 0, -8, -12, -25, 0, 10, 2, -14, 20, -14, -38, 11;
      8, 21, 19, 0, -7, -9, -20, -1, 8, 1, -11, 16, -9, -30, 9;
      3, 8, 7, 0, -2, -4, -7, 0, 3, 0, -4, 6, -4, -11, 4;
      2, 5, 5, 0, -2, -2, -5, 0, 2, 0, -3, 4, -2, -7, 2;
      -1, -2, -2, 0, 1, 1, 2, 1, -1, 0, 1, -2, 0, 3, -1;
      -2, -4, -4, 0, 1, 2, 4, 0, -2, 0, 2, -3, 2, 6, -2;
      7, 20, 17, 0, -6, -8, -18, 0, 7, 1, -10, 14, -10, -27, 8;
      5, 14, 12, 0, -4, -6, -13, 0, 5, 1, -7, 10, -7, -19, 6;
      1, 2, 2, 0, -1, -1, -2, 0, 1, 0, -1, 2, -1, -3, 1]

theorem block_mul :
    Matrix.of (fun t t' => MatMulKoszul.block forms (rowsZ t) (colsZ t')) * inverseZ = 1 := by
  decide +kernel

theorem main (R : Type) [Field R] [CharZero R] :
    25 ≤ OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplication R 3 4 5) := by
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  have h := Tensor.le_borderRank_matMul_of_koszul_block R forms rowsZ colsZ inverseZ block_mul 5
  omega

end MatrixAlgebras.R002134