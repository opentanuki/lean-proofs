import Catalogue.Sl3LieAlgebra
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Complex.Basic

namespace SpecialLinearLieAlgebras.R004254
open OpenTanuki Catalogue

theorem main  :
    8 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.sl3LieBracket ℂ)) := by
  have hb : StraightLine.multiplicativeComplexity (bilinearPolynomials (sl3LieBracket ℂ)) =
      StraightLine.multiplicativeComplexity (Tensor.slBracket ℂ 3).bilinearPolynomial :=
    Phase1.multiplicativeComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  exact Tensor.le_multiplicativeComplexity_of_intWitnesses ℂ (Tensor.slBracket ℤ 3) _
    (Tensor.slBracket_eq_cast ℂ 3)
    ![0, 1, 2, 3, 4, 5, 6, 7]
    ![0, 0, 2, 1, 2, 0, 0, 3]
    ![7, 3, 7, 2, 5, 4, 2, 5]
    (by decide +kernel) (by decide +kernel)

end SpecialLinearLieAlgebras.R004254