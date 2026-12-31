import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities

namespace MatrixAlgebras.R000906
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    8 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R 2 2 4)) := by
  have _ := hcard
  rw [multiplicativeComplexity_bilinearPolynomials_of_eval _ _ fun _ _ => rfl]
  exact (Tensor.le_multiplicativeComplexity_matMul R 2 2 4 (by norm_num)).trans' (by norm_num)

end MatrixAlgebras.R000906