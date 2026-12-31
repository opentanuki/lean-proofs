import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities

/-! For `n ≥ 1`, a straight-line program for the product of an `m × n` and an `n × p` matrix over
a field needs at least `mp` multiplications: its `mp` outputs are linearly independent quadratic
forms. -/

namespace MatrixAlgebras.R000114
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] (m n p : ℕ) (h_n : 1 ≤ n) :
    (m * p) ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R m n p)) := by
  rw [multiplicativeComplexity_bilinearPolynomials_of_eval _ _ fun _ _ => rfl]
  exact Tensor.le_multiplicativeComplexity_matMul R m n p h_n

end MatrixAlgebras.R000114