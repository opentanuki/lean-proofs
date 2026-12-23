import OpenTanuki.Catalogue.MatMulKoszul
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of a `2 × 3` matrix by a `3 × 4` matrix has
border rank at least 14. The first mode is restricted to five integer linear forms, and a `14 × 14`
submatrix of the Koszul block of one column, which has determinant `-1`, gives a `56 × 56` minor of
the Koszul flattening with factor four. -/

namespace MatrixAlgebras.R000136

open OpenTanuki

private def forms : Matrix (Fin 5) (Fin (2 * 3)) ℤ :=
  !![1, 1, -1, -1, 1, 1;
      1, 1, 0, -1, 0, -1;
      0, 1, 1, -1, 0, -1;
      -1, 0, -1, 0, -1, -1;
      -1, 0, -1, 1, 0, 0]

private def rowsZ : Fin 14 → Fin 5 × Fin 3 :=
  ![(0, 0), (0, 1), (2, 0), (1, 0), (3, 0), (4, 0), (0, 2), (2, 2), (2, 1), (1, 1), (3, 1), (3, 2), (1, 2), (4, 1)]

private def colsZ : Fin 14 → (Fin 5 × Fin 5) × Fin 2 :=
  ![((0, 1), 0), ((0, 1), 1), ((0, 2), 0), ((0, 2), 1), ((0, 3), 0), ((0, 4), 0), ((0, 4), 1), ((1, 2), 0), ((1, 2), 1), ((1, 3), 0), ((1, 3), 1), ((1, 4), 0), ((1, 4), 1), ((2, 3), 0)]

private def inverseZ : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-3, 1, -2, -3, 0, 3, 0, -1, 2, 0, 3, 0, 0, 0;
      5, 1, 2, 4, 0, -4, -2, 1, -2, 1, -3, 0, -1, 1;
      3, 0, 2, 3, 0, -3, 0, 1, -2, 0, -3, 0, 0, 0;
      1, 0, 1, 1, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0;
      12, 4, 6, 10, 1, -10, -4, 2, -4, 4, -9, 1, -2, 2;
      -15, -5, -7, -12, -1, 12, 5, -2, 5, -5, 10, -1, 3, -3;
      7, -1, 4, 6, 0, -6, -1, 2, -4, 0, -6, 0, 0, 0;
      -4, 0, -3, -4, 0, 4, 0, -1, 2, 0, 4, 0, 0, 0;
      4, 2, 2, 3, 1, -3, -2, 1, -1, 2, -3, 0, -1, 1;
      -18, -6, -9, -15, -2, 15, 6, -3, 6, -6, 13, -1, 3, -3;
      -6, -2, -3, -5, 0, 5, 2, -1, 2, -2, 4, 0, 1, -1;
      8, 6, 3, 6, 1, -6, -4, 0, -1, 5, -4, 1, -3, 2;
      -14, 2, -8, -12, 0, 13, 2, -4, 8, 0, 12, 0, 0, -1;
      6, 2, 3, 5, 1, -5, -2, 1, -2, 2, -5, 0, -1, 1]

private theorem block_mul :
    Matrix.of (fun t t' => MatMulKoszul.block forms (rowsZ t) (colsZ t')) * inverseZ = 1 := by
  decide +kernel

/-- Over the field with two elements, the multiplication of a `2 × 3` matrix by a `3 × 4` matrix
has border rank at least 14. -/
theorem main : 14 ≤ borderRank (Tensor.matMul (R := ZMod 2) 2 3 4) := by
  have h := Tensor.le_borderRank_matMul_of_koszul_block (ZMod 2) forms rowsZ colsZ inverseZ
    block_mul 4
  change 14 * 4 ≤ 4 * _ at h
  omega

end MatrixAlgebras.R000136
