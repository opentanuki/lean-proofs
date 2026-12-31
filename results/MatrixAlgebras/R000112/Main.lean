import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.MatMulSchoolbook

namespace MatrixAlgebras.R000112
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] (m n p : ℕ) :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.matrixMultiplication R m n p)) ≤ (m * p * (2 * n - 1)) := by
  rw [coordinatePolynomials_of_eval _ _ fun _ _ => rfl]
  exact Tensor.totalComplexity_matMul_le R m n p

end MatrixAlgebras.R000112