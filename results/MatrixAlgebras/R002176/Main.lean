import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.MatMulKoszul

namespace MatrixAlgebras.R002176
open OpenTanuki Catalogue

/-- Integer linear forms on `3 × 4` matrices that restrict the first factor. -/
def forms : Matrix (Fin 3) (Fin (3 * 4)) ℤ :=
  !![-1, 1, -1, 1, -1, 0, 1, -1, 1, 0, 0, 1;
      -1, -1, 0, -1, 1, 0, 1, 0, -1, -1, -1, -1;
      1, -1, 0, 1, -1, 1, -1, 0, -1, 0, 0, 0]

/-- Rows of the Koszul block of one column. -/
def rowsZ : Fin 9 → Fin 3 × Fin 4 :=
  ![(1, 0), (0, 0), (2, 2), (2, 1), (0, 1), (0, 2), (0, 3), (1, 1), (1, 3)]

/-- Columns of the Koszul block of one column. -/
def colsZ : Fin 9 → (Fin 3 × Fin 3) × Fin 3 :=
  ![((0, 1), 0), ((0, 2), 2), ((0, 2), 1), ((1, 2), 0), ((1, 2), 2), ((0, 1), 2), ((0, 1), 1), ((1, 2), 1), ((0, 2), 0)]

/-- The inverse of the selected `9 × 9` submatrix of the block. -/
def inverseZ : Matrix (Fin 9) (Fin 9) ℤ :=
  !![4, 0, 1, 3, -1, -2, 1, 5, -2;
      -1, -1, 0, -1, 0, 1, 0, -1, 1;
      6, 0, 2, 4, -1, -4, 1, 8, -2;
      -2, 0, -1, -1, 0, 1, 0, -3, 1;
      5, 0, 2, 4, -1, -3, 1, 7, -2;
      -1, 0, 0, -1, 0, 0, -1, -1, 1;
      5, 0, 2, 3, -1, -3, 0, 7, -1;
      2, 0, 0, 2, -1, -1, 1, 3, -1;
      3, 0, 1, 2, -1, -2, 1, 4, -1]

theorem block_mul :
    Matrix.of (fun t t' => MatMulKoszul.block forms (rowsZ t) (colsZ t')) * inverseZ = 1 := by
  decide +kernel

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    27 ≤ OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplication R 3 4 6) := by
  have _ := hcard
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  have h := Tensor.le_borderRank_matMul_of_koszul_block R forms rowsZ colsZ inverseZ block_mul 6
  omega

end MatrixAlgebras.R002176