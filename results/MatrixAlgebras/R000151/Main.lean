import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities

namespace MatrixAlgebras.R000151
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] (m p : ℕ) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R m 2 p)) ≤ (m * p + m + p) := by
  rw [quadraticComplexity_bilinearPolynomials_of_eval _ _ fun _ _ => rfl]
  exact StraightLine.quadraticComplexity_matMul_winograd_le R m 2 p _ rfl (by simp)

end MatrixAlgebras.R000151