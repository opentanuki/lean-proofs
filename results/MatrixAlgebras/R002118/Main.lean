import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.MatMulKoszul

namespace MatrixAlgebras.R002118
open OpenTanuki Catalogue

/-- Integer linear forms on `3 × 4` matrices that restrict the first factor. -/
def forms : Matrix (Fin 4) (Fin (3 * 4)) ℤ :=
  !![1, 0, 1, 0, 0, 0, 0, 0, 1, -1, 1, 0;
      -1, 0, 0, 0, 1, 0, -1, 0, -1, -1, 0, 1;
      1, 1, 0, 1, 0, 0, 1, 0, -1, 0, 0, -1;
      0, 1, -1, 1, 0, -1, 0, -1, 0, 0, 1, 0]

/-- Rows of the Koszul block of one column. -/
def rowsZ : Fin 14 → Fin 4 × Fin 4 :=
  ![(0, 0), (1, 0), (2, 2), (0, 1), (2, 3), (3, 2), (3, 3), (1, 1), (0, 2), (3, 0), (2, 0), (2, 1), (1, 3), (1, 2)]

/-- Columns of the Koszul block of one column. -/
def colsZ : Fin 14 → (Fin 4 × Fin 4) × Fin 3 :=
  ![((0, 2), 0), ((1, 2), 0), ((2, 3), 0), ((0, 1), 1), ((2, 3), 1), ((0, 3), 1), ((2, 3), 2), ((0, 1), 0), ((0, 3), 0), ((1, 2), 1), ((0, 1), 2), ((0, 2), 2), ((1, 3), 1), ((1, 3), 2)]

/-- The inverse of the selected `14 × 14` submatrix of the block. -/
def inverseZ : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 3, 0, 0, 3, 0, -1, 0, -1, 1, -2, -3, -1, -2;
      -1, 4, 1, 0, 2, 0, -2, 0, -1, 1, -2, -2, -1, -3;
      0, 4, 2, 0, 1, -1, -3, 0, 0, 1, -2, 0, -2, -4;
      1, 0, 1, 0, -2, 0, -1, 0, 0, 0, 0, 2, 0, -1;
      0, 4, 2, 0, 0, -1, -3, 0, 0, 1, -2, 0, -2, -4;
      -2, 3, -1, -1, 5, 0, 0, -1, -2, 1, -2, -5, 0, -1;
      -1, 6, 2, 0, 3, -1, -3, 0, -1, 2, -3, -2, -3, -5;
      -1, 3, 1, 0, 2, 0, -2, -1, -1, 1, -2, -2, 0, -3;
      -1, 0, -1, 0, 2, 0, 1, 0, -1, 0, 0, -2, 0, 1;
      0, 1, 1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1;
      0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0;
      0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0;
      -1, 4, 1, 0, 2, 0, -2, 0, -1, 1, -2, -2, -2, -3;
      -1, 2, 0, 0, 2, 0, -1, 0, -1, 1, -1, -2, -1, -1]

theorem block_mul :
    Matrix.of (fun t t' => MatMulKoszul.block forms (rowsZ t) (colsZ t')) * inverseZ = 1 := by
  decide +kernel

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    19 ≤ OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplication R 3 4 4) := by
  have _ := hcard
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  have h := Tensor.le_borderRank_matMul_of_koszul_block R forms rowsZ colsZ inverseZ block_mul 4
  omega

end MatrixAlgebras.R002118