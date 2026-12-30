import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.MatMulKoszul
import OpenTanuki.Catalogue.MatMulKoszul
import OpenTanuki.Catalogue.MatMulKoszul

namespace MatrixAlgebras.R001241
open OpenTanuki Catalogue

/-- Integer linear forms on `2 × 3` matrices that restrict the first factor. -/
def forms : Matrix (Fin 4) (Fin (2 * 3)) ℤ :=
  !![0, 0, 0, 0, -1, 0;
      0, -1, 1, 0, 1, 1;
      -1, 0, 0, 0, -1, 0;
      0, 0, -1, 0, 0, 0]

/-- Rows of the Koszul block of one column. -/
def rowsZ : Fin 10 → Fin 4 × Fin 3 :=
  ![(1, 1), (0, 1), (0, 2), (1, 2), (0, 0), (3, 0), (1, 0), (3, 2), (2, 2), (2, 1)]

/-- Columns of the Koszul block of one column. -/
def colsZ : Fin 10 → (Fin 4 × Fin 4) × Fin 2 :=
  ![((0, 1), 1), ((0, 1), 0), ((0, 3), 0), ((1, 3), 0), ((0, 2), 0), ((2, 3), 0), ((1, 2), 0), ((1, 3), 1), ((1, 2), 1), ((0, 2), 1)]

/-- The inverse of the selected `10 × 10` submatrix of the block. -/
def inverseZ : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, 0, 0, 0, 0, -1, 1, 0, -1, 0;
      1, -1, 0, 0, 0, 0, -1, 0, 0, -1;
      2, -1, -1, 0, 0, -1, 0, 0, -1, -1;
      0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, -1, 0, 0;
      0, 0, 0, 0, 0, -1, 1, 0, -1, 0;
      0, 0, 0, 0, 0, -1, 2, 0, -1, 1]

theorem block_mul :
    Matrix.of (fun t t' => MatMulKoszul.block forms (rowsZ t) (colsZ t')) * inverseZ = 1 := by
  decide +kernel

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    10 ≤ OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplication R 2 3 3) := by
  have _ := hcard
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  have h := Tensor.le_borderRank_matMul_of_koszul_block R forms rowsZ colsZ inverseZ block_mul 3
  omega

end MatrixAlgebras.R001241