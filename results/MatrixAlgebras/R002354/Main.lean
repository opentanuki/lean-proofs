import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.MatMulKoszul

namespace MatrixAlgebras.R002354
open OpenTanuki Catalogue

/-- Integer linear forms on `4 × 5` matrices that restrict the first factor. -/
def forms : Matrix (Fin 4) (Fin (4 * 5)) ℤ :=
  !![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 1, 0, 0, 0;
      0, 0, 1, 1, 1, -1, 0, -1, 0, 0, 1, 0, -1, 0, 0, -1, -1, 1, 0, 0;
      0, -1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, 1, -1, 0, 0, -1, 1, -1;
      0, 0, 1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Rows of the Koszul block of one column. -/
def rowsZ : Fin 19 → Fin 4 × Fin 5 :=
  ![(3, 2), (3, 4), (1, 2), (0, 4), (0, 0), (3, 0), (1, 0), (3, 3), (2, 3), (2, 2), (1, 3), (2, 4), (1, 4), (2, 0), (3, 1), (2, 1), (1, 1), (0, 2), (0, 3)]

/-- Columns of the Koszul block of one column. -/
def colsZ : Fin 19 → (Fin 4 × Fin 4) × Fin 4 :=
  ![((1, 3), 3), ((2, 3), 3), ((1, 3), 0), ((0, 2), 1), ((0, 1), 3), ((0, 3), 3), ((0, 1), 0), ((0, 3), 0), ((1, 2), 0), ((1, 2), 3), ((0, 1), 1), ((2, 3), 1), ((0, 2), 0), ((0, 2), 3), ((1, 3), 2), ((0, 2), 2), ((0, 1), 2), ((1, 3), 1), ((1, 2), 2)]

/-- The inverse of the selected `19 × 19` submatrix of the block. -/
def inverseZ : Matrix (Fin 19) (Fin 19) ℤ :=
  !![1, 0, 0, 0, 0, 1, 0, 1, 0, 2, -4, 0, -2, 0, 1, 4, 0, 0, 4;
      0, -1, -3, 0, -2, 0, -8, -2, 4, -1, 8, 1, 0, 4, 0, -16, -4, 2, -18;
      0, -1, -1, 0, -1, 0, -4, -1, 2, -1, 4, 1, 0, 2, 0, -8, -2, 1, -9;
      0, 3, 6, -1, 4, 0, 16, 3, -9, 4, -18, -3, 0, -8, 0, 36, 8, -4, 39;
      0, 1, 2, 0, 1, 0, 5, 1, -2, 1, -5, -1, 0, -2, 0, 10, 2, -1, 11;
      1, 0, 0, 0, 0, 1, 0, 1, 0, 2, -4, 0, -2, 0, 0, 4, 0, 0, 4;
      0, 1, 2, 0, 1, 0, 4, 1, -2, 1, -5, -1, 0, -2, 0, 10, 2, -1, 11;
      0, -2, -4, 0, -3, 0, -12, -2, 6, -2, 12, 2, 0, 6, 0, -24, -6, 3, -27;
      0, 1, 2, 0, 1, 0, 4, 1, -2, 0, -4, -1, 0, -2, 0, 8, 2, -1, 9;
      0, -1, -2, 0, -1, 0, -4, -1, 2, -1, 5, 1, 0, 2, 0, -9, -2, 1, -10;
      0, -3, -6, 0, -4, 0, -14, -3, 6, -2, 14, 3, 0, 6, 0, -28, -7, 3, -31;
      0, 1, 2, 0, 1, 0, 4, 1, -2, 0, -4, 0, 0, -2, 0, 8, 2, -1, 9;
      0, 1, 2, 0, 1, 0, 4, 1, -1, 0, -4, -1, 0, -2, 0, 8, 2, -1, 9;
      0, 2, 4, 0, 2, 0, 8, 2, -3, 1, -8, -2, 0, -3, 0, 16, 4, -2, 18;
      2, 1, 3, 0, 2, 1, 8, 3, -4, 4, -14, -1, -3, -4, 1, 22, 4, -2, 24;
      0, -3, -6, 0, -3, 0, -12, -3, 5, -2, 13, 3, 0, 5, 0, -26, -6, 3, -28;
      0, -2, -4, 0, -2, 0, -9, -2, 4, -1, 9, 2, 0, 4, 0, -18, -5, 2, -20;
      0, -1, -1, 0, -1, 0, -4, -1, 2, -2, 6, 1, 1, 2, 0, -10, -2, 1, -11;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1]

theorem block_mul :
    Matrix.of (fun t t' => MatMulKoszul.block forms (rowsZ t) (colsZ t')) * inverseZ = 1 := by
  decide +kernel

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    32 ≤ OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplication R 4 5 5) := by
  have _ := hcard
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  have h := Tensor.le_borderRank_matMul_of_koszul_block R forms rowsZ colsZ inverseZ block_mul 5
  omega

end MatrixAlgebras.R002354