import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities

namespace MatrixAlgebras.R000158
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] (p : ℕ) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R 2 2 p)) ≤ (3 * p + 2) := by
  rw [quadraticComplexity_bilinearPolynomials_of_eval _ _ fun _ _ => rfl]
  exact StraightLine.quadraticComplexity_matMul_winograd_le R 2 2 p _ rfl (by omega)

end MatrixAlgebras.R000158