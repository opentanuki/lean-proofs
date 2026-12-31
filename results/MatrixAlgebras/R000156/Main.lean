import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities

namespace MatrixAlgebras.R000156
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] (p : ℕ) :
    (2 * p) ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R 2 2 p)) := by
  rw [multiplicativeComplexity_bilinearPolynomials_of_eval _ _ fun _ _ => rfl]
  exact Tensor.le_multiplicativeComplexity_matMul R 2 2 p (by norm_num)

end MatrixAlgebras.R000156