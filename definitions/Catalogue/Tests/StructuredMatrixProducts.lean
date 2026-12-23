import Catalogue.Maps.UpperTriangularTimesDenseMatrixMultiplication
import Catalogue.Maps.SymmetricTimesDenseMatrixMultiplication
import Catalogue.Maps.ZeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication
import Catalogue.Maps.DiagonalPlusSkewTimesDenseMatrixMultiplication
import Catalogue.Maps.UpperTriangularTimesLowerTriangularMatrixMultiplication
import Catalogue.Maps.UpperTriangularTimesSymmetricMatrixMultiplication
import Catalogue.Maps.UpperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication
import Catalogue.Maps.UpperTriangularTimesDiagonalPlusSkewMatrixMultiplication
import Catalogue.Maps.ProductOfTwoSymmetricMatrices
import Catalogue.Maps.SymmetricTimesZeroDiagonalSkewSymmetricMatrixMultiplication
import Catalogue.Maps.SymmetricTimesDiagonalPlusSkewMatrixMultiplication
import Catalogue.Maps.ProductOfTwoZeroDiagonalSkewSymmetricMatrices
import Catalogue.Maps.ProductOfTwoDiagonalPlusSkewMatrices

/-! Checks of the products of structured matrices against the records M000200 to M000212: for
`n = 3`, and `p = 2` for a dense second factor, the products of sample matrices, with the expected
entries computed outside Lean from the records' descriptions of the coordinates. Every kind of
coordinate occurs: diagonal entries, entries above the diagonal, and their reflections below it. -/

namespace Catalogue.Tests.StructuredMatrixProducts

open Catalogue

example : upperTriangularTimesDenseMatrixMultiplication ℤ 3 2
    ![2, 3, 5, 7, 11, 13] ![1, -2, 4, 3, -1, 6] =
      ![9, 35, 17, 87, -13, 78] := by
  decide

example : symmetricTimesDenseMatrixMultiplication ℤ 3 2
    ![2, 3, 5, 7, 11, 13] ![1, -2, 4, 3, -1, 6] =
      ![9, 35, 20, 81, 36, 101] := by
  decide

example : zeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication ℤ 3 2
    ![2, 3, 5] ![1, -2, 4, 3, -1, 6] =
      ![5, 24, -7, 34, -23, -9] := by
  decide

example : diagonalPlusSkewTimesDenseMatrixMultiplication ℤ 3 2
    ![2, 3, 5, 7, 11, 13] ![1, -2, 4, 3, -1, 6] =
      ![9, 35, 14, 93, -62, 55] := by
  decide

example : upperTriangularTimesLowerTriangularMatrixMultiplication ℤ 3
    ![2, 3, 5, 7, 11, 13] ![1, -2, 4, 3, -1, 6] =
      ![11, 7, 30, 19, 17, 66, 39, -13, 78] := by
  decide

example : upperTriangularTimesSymmetricMatrixMultiplication ℤ 3
    ![2, 3, 5, 7, 11, 13] ![1, -2, 4, 3, -1, 6] =
      ![16, 0, 35, 30, 10, 59, 52, -13, 78] := by
  decide

example : upperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication ℤ 3
    ![2, 3, 5, 7, 11, 13] ![1, -2, 4] =
      ![7, -18, 8, 15, -44, 28, 26, -52, 0] := by
  decide

example : upperTriangularTimesDiagonalPlusSkewMatrixMultiplication ℤ 3
    ![2, 3, 5, 7, 11, 13] ![1, -2, 4, 3, -1, 6] =
      ![-12, 10, 35, -30, 32, 59, -52, 13, 78] := by
  decide

example : productOfTwoSymmetricMatrices ℤ 3
    ![2, 3, 5, 7, 11, 13] ![1, -2, 4, 3, -1, 6] =
      ![16, 0, 35, 33, 4, 71, 35, 10, 87] := by
  decide

example : symmetricTimesZeroDiagonalSkewSymmetricMatrixMultiplication ℤ 3
    ![2, 3, 5, 7, 11, 13] ![1, -2, 4] =
      ![7, -18, 8, 15, -41, 22, 15, -47, 34] := by
  decide

example : symmetricTimesDiagonalPlusSkewMatrixMultiplication ℤ 3
    ![2, 3, 5, 7, 11, 13] ![1, -2, 4, 3, -1, 6] =
      ![-12, 10, 35, -27, 26, 71, -25, 36, 87] := by
  decide

example : productOfTwoZeroDiagonalSkewSymmetricMatrices ℤ 3
    ![2, 3, 5] ![1, -2, 4] =
      ![4, -12, 8, 10, -22, 4, 5, -3, -14] := by
  decide

example : productOfTwoDiagonalPlusSkewMatrices ℤ 3
    ![2, 3, 5, 7, 11, 13] ![1, -2, 4, 3, -1, 6] =
      ![-12, 10, 35, -33, 38, 47, -79, -10, 69] := by
  decide

end Catalogue.Tests.StructuredMatrixProducts
