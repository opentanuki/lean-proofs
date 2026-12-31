import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities

namespace MatrixAlgebras.R000855
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] [CharZero R] :
    30 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R 2 2 15)) := by
  rw [multiplicativeComplexity_bilinearPolynomials_of_eval _ _ fun _ _ => rfl]
  exact (Tensor.le_multiplicativeComplexity_matMul R 2 2 15 (by norm_num)).trans' (by norm_num)

end MatrixAlgebras.R000855