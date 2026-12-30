import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.MatMulKoszul

namespace MatrixAlgebras.R002226
open OpenTanuki Catalogue

/-- Integer linear forms on `3 × 5` matrices that restrict the first factor. -/
def forms : Matrix (Fin 4) (Fin (3 * 5)) ℤ :=
  !![0, 0, 0, 0, -1, 0, 0, 0, 1, -1, 0, 0, 1, 0, 0;
      0, 0, 0, 1, 0, -1, 0, 0, 0, 1, -1, 0, 0, 0, 0;
      0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0;
      0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, -1, 0]

/-- Rows of the Koszul block of one column. -/
def rowsZ : Fin 17 → Fin 4 × Fin 5 :=
  ![(0, 0), (2, 4), (3, 0), (0, 1), (0, 3), (1, 4), (1, 0), (0, 2), (2, 2), (1, 3), (3, 3), (3, 2), (1, 1), (0, 4), (3, 4), (1, 2), (2, 0)]

/-- Columns of the Koszul block of one column. -/
def colsZ : Fin 17 → (Fin 4 × Fin 4) × Fin 3 :=
  ![((0, 1), 1), ((1, 2), 1), ((2, 3), 1), ((0, 2), 1), ((0, 3), 2), ((0, 2), 0), ((0, 2), 2), ((0, 3), 1), ((2, 3), 0), ((1, 3), 1), ((1, 3), 0), ((0, 1), 2), ((1, 3), 2), ((0, 3), 0), ((1, 2), 0), ((1, 2), 2), ((0, 1), 0)]

/-- The inverse of the selected `17 × 17` submatrix of the block. -/
def inverseZ : Matrix (Fin 17) (Fin 17) ℤ :=
  !![-2, 2, 0, -4, 1, -1, 0, -1, -3, 1, -2, 3, -1, 1, -1, 2, 3;
      0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      -5, 4, 1, -9, 3, -3, 1, -2, -7, 3, -5, 6, -2, 1, -2, 5, 7;
      2, -1, 0, 4, -1, 1, -1, 1, 3, -1, 2, -3, 1, 0, 1, -2, -3;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
      -2, 2, 0, -4, 1, -1, 0, -1, -3, 1, -2, 3, -1, 0, -1, 2, 3;
      -2, 1, 0, -3, 1, -1, 1, -1, -3, 1, -2, 2, -1, 0, -1, 2, 3;
      1, -2, 0, 3, -1, 1, 1, 1, 2, -1, 1, -2, 1, -1, 1, -1, -2;
      2, -1, 0, 3, -1, 1, -1, 1, 2, -1, 2, -2, 1, 0, 1, -2, -3;
      5, -4, 0, 9, -3, 3, -1, 2, 7, -3, 5, -6, 3, -1, 2, -5, -8;
      1, 1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1;
      -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1;
      2, -1, 0, 3, -1, 1, -1, 0, 3, -1, 2, -2, 1, 0, 1, -2, -3;
      -3, 2, 0, -5, 2, -2, 1, -1, -4, 1, -3, 3, -1, 0, -1, 3, 4;
      0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
      -1, 0, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, 1, 1]

theorem block_mul :
    Matrix.of (fun t t' => MatMulKoszul.block forms (rowsZ t) (colsZ t')) * inverseZ = 1 := by
  decide +kernel

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    28 ≤ OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplication R 3 5 5) := by
  have _ := hcard
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  have h := Tensor.le_borderRank_matMul_of_koszul_block R forms rowsZ colsZ inverseZ block_mul 5
  omega

end MatrixAlgebras.R002226