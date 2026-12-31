import Catalogue.MatrixAlgebras
import OpenTanuki.Algebra.QuadraticAlderStrassen
import OpenTanuki.Standard.Strassen

namespace MatrixAlgebras.R003940
open OpenTanuki Catalogue
open Module

theorem main (R : Type) [Field R] :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R 2 2 2)) = 7 := by
  have he : OpenTanuki.StraightLine.quadraticComplexity
      (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R 2 2 2)) =
      OpenTanuki.StraightLine.quadraticComplexity (Tensor.matMul 2 2 2 : Tensor _ _ _ R).bilinearPolynomial :=
    quadraticComplexity_bilinearPolynomials_of_eval _ _ (fun _ _ => rfl)
  have hm : OpenTanuki.StraightLine.quadraticComplexity
      (OpenTanuki.bilinearPolynomials (LinearMap.mul R (MatrixAlgebras 2 R))) =
      OpenTanuki.StraightLine.quadraticComplexity (Tensor.matMul 2 2 2 : Tensor _ _ _ R).bilinearPolynomial := by
    rw [quadraticComplexity_bilinearPolynomials_mul (MatrixAlgebras.basis 2 R),
      MatrixAlgebras.structureTensor_basis]
  have hl : 2 * finrank R (MatrixAlgebras 2 R) - 1 ≤ OpenTanuki.StraightLine.quadraticComplexity
      (OpenTanuki.bilinearPolynomials (LinearMap.mul R (MatrixAlgebras 2 R))) :=
    quadraticComplexity_alderStrassen_simple R (MatrixAlgebras 2 R)
  have hd : finrank R (MatrixAlgebras 2 R) = 4 := by
    simp [MatrixAlgebras, Module.finrank_matrix]
  have hu := Tensor.quadraticComplexity_le_tensorRank (Tensor.matMul 2 2 2 : Tensor _ _ _ R)
  have hs := tensorRank_matMul_two_le (R := R)
  omega

end MatrixAlgebras.R003940