import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities

namespace MatrixAlgebras.R002046
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] [CharZero R] :
    12 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R 3 3 4)) := by
  rw [multiplicativeComplexity_bilinearPolynomials_of_eval _ _ fun _ _ => rfl]
  exact (Tensor.le_multiplicativeComplexity_matMul R 3 3 4 (by norm_num)).trans' (by norm_num)

end MatrixAlgebras.R002046