import Catalogue.Maps.SymmetricMatrixVectorProduct
import Catalogue.Maps.ToeplitzMatrixVectorProduct
import Catalogue.Maps.HankelMatrixVectorProduct
import Catalogue.Maps.ToeplitzPlusHankelMatrixVectorProduct
import Catalogue.Maps.SparseMatrixVectorProduct
import Catalogue.Maps.BandMatrixVectorProduct
import Catalogue.Maps.TridiagonalMatrixVectorProduct
import Catalogue.Maps.VandermondeMatrixVectorProduct

/-! Checks of the matrix-vector products against the records M000104 (Sparse), M000105 (Symmetric),
M000106 (Toeplitz), M000107 (Hankel), M000108 (Toeplitz-plus-Hankel), M000110 (Vandermonde), M001108
(Band), and M001110 (Tridiagonal): products of sample matrices and vectors, with rectangular `3 × 4`
Toeplitz and Hankel matrices, a band with different bandwidths, and the expected values computed
outside Lean from the records' formulas. The numbers of coordinates of a band and of a tridiagonal
matrix agree with the records' formulas. -/

namespace Catalogue.Tests.MatrixVectorProducts

open Catalogue MvPolynomial

example : symmetricMatrixVectorProduct ℤ 3 ![2, 3, 5, 7, 11, 13] ![1, -2, 4] = ![16, 33, 35] := by
  decide

example : toeplitzMatrixVectorProduct ℤ 3 4 ![2, 3, 5, 7, 11, 13] ![1, -2, 4, 3] =
    ![15, 26, 34] := by
  decide

example : hankelMatrixVectorProduct ℤ 3 4 ![2, 3, 5, 7, 11, 13] ![1, -2, 4, 3] =
    ![37, 54, 74] := by
  decide

example : toeplitzPlusHankelMatrixVectorProduct ℤ 3 (by norm_num) ![2, 3, 5, 7, 11, 13, 17, 19]
    ![1, -2, 4] = ![59, 51, 72] := by
  decide

example : sparseMatrixVectorProduct ℤ 2 3 3 ![(1, 2), (0, 0), (1, 0)] ![5, 7, 11] ![1, -2, 4] =
    ![7, 31] := by
  decide

/-! A band with `n = 4`, `p = 1`, and `q = 2` has `4 · 4 - 1 - 3 = 12` coordinates. -/

example : (bandPositions 4 1 2).length = 4 * (1 + 2 + 1) - 1 * 2 / 2 - 2 * 3 / 2 := by
  decide

example : bandMatrixVectorProduct ℤ 4 1 2 ![2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
    ![1, -2, 4, 3] = ![12, 45, 55, 87] := by
  decide

/-! A tridiagonal `4 × 4` matrix has `3 · 4 - 2 = 10` coordinates. -/

example : (bandPositions 4 1 1).length = 3 * 4 - 2 := by
  decide

example : tridiagonalMatrixVectorProduct ℤ 4 ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29] ![1, -2, 4, 3] =
    ![-4, 35, 99, 179] := by
  decide

example : (fun i => eval ![2, 3, 5, 1, -2, 4] (vandermondeMatrixVectorProduct ℤ 3 i)) =
    ![13, 31, 91] := by
  simp only [vandermondeMatrixVectorProduct, map_sum, map_mul, map_pow, eval_X]
  decide

end Catalogue.Tests.MatrixVectorProducts
