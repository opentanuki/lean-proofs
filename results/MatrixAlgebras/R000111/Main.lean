import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount

namespace MatrixAlgebras.R000111
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] (m n p : ℕ) (h_m : 1 ≤ m) (h_n : 1 ≤ n) (h_p : 1 ≤ p) :
    ((max (m * p) (m * n + n * p - m * p))) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.matrixMultiplication R m n p)) := by
  rw [coordinatePolynomials_of_eval _ _ fun _ _ => rfl]
  have h₁ := Tensor.le_totalComplexity_matMul R m n p h_n
  have h₂ := Tensor.add_le_totalComplexity_matMul (R := R) m n p h_m h_p
  omega

end MatrixAlgebras.R000111