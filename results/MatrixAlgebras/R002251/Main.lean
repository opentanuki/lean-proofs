import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.MatMulKoszul

namespace MatrixAlgebras.R002251
open OpenTanuki Catalogue

/-- Integer linear forms on `3 × 5` matrices that restrict the first factor. -/
def forms : Matrix (Fin 4) (Fin (3 * 5)) ℤ :=
  !![0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0;
      1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]

/-- Rows of the Koszul block of one column. -/
def rowsZ : Fin 16 → Fin 4 × Fin 5 :=
  ![(3, 3), (2, 3), (0, 0), (2, 1), (0, 1), (1, 3), (3, 4), (3, 2), (3, 1), (1, 2), (2, 2), (0, 3), (1, 0), (3, 0), (1, 1), (0, 2)]

/-- Columns of the Koszul block of one column. -/
def colsZ : Fin 16 → (Fin 4 × Fin 4) × Fin 3 :=
  ![((1, 3), 0), ((2, 3), 0), ((0, 1), 0), ((1, 2), 0), ((0, 3), 2), ((0, 1), 2), ((0, 2), 2), ((2, 3), 2), ((0, 2), 1), ((0, 1), 1), ((0, 2), 0), ((0, 3), 0), ((1, 2), 1), ((2, 3), 1), ((1, 3), 2), ((0, 3), 1)]

/-- The inverse of the selected `16 × 16` submatrix of the block. -/
def inverseZ : Matrix (Fin 16) (Fin 16) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
      0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1;
      1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
      0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1;
      1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0;
      -1, 0, -1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0;
      -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
      1, -1, 0, -1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1]

theorem block_mul :
    Matrix.of (fun t t' => MatMulKoszul.block forms (rowsZ t) (colsZ t')) * inverseZ = 1 := by
  decide +kernel

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    32 ≤ OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplication R 3 5 6) := by
  have _ := hcard
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  have h := Tensor.le_borderRank_matMul_of_koszul_block R forms rowsZ colsZ inverseZ block_mul 6
  omega

end MatrixAlgebras.R002251