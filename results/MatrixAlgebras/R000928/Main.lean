import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities

namespace MatrixAlgebras.R000928
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    10 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R 2 2 5)) := by
  have _ := hcard
  rw [multiplicativeComplexity_bilinearPolynomials_of_eval _ _ fun _ _ => rfl]
  exact (Tensor.le_multiplicativeComplexity_matMul R 2 2 5 (by norm_num)).trans' (by norm_num)

end MatrixAlgebras.R000928