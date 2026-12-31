import Catalogue.AlgebrasWithStructureConstants
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Complex.Basic
import OpenTanuki.Catalogue.SignedSchoolbook
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Catalogue.Hessian
import Catalogue.RankHelpers.BilinearQuantities

namespace AlgebrasWithStructureConstants.R004035
open OpenTanuki Catalogue

theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.structureConstantMultiplication 2 ℂ (OpenTanuki.Tensor.ofProducts _ _ [((0, 0), 0), ((0, 1), 1)]))) = 2 := by
  unfold Catalogue.structureConstantMultiplication
  rw [Phase1.quadraticComplexity_bilinearPolynomials_structAlg]
  apply le_antisymm
  · exact (Tensor.quadraticComplexity_le_tensorRank _).trans
      ((Tensor.tensorRank_le_card_support (Tensor.ofProducts ℤ 2 [((0, 0), 0), ((0, 1), 1)]) _
        (fun u v o h => by rw [Tensor.ofProducts_eq_cast, h, Int.cast_zero])).trans (by decide +kernel))
  · exact (Tensor.le_multiplicativeComplexity_of_intWitnesses ℂ (Tensor.ofProducts ℤ 2 [((0, 0), 0), ((0, 1), 1)]) _
      (Tensor.ofProducts_eq_cast ℂ 2 _) ![0, 1] ![0, 0] ![0, 1] (by decide +kernel) (by decide +kernel)).trans
      (Tensor.multiplicativeComplexity_le_quadraticComplexity _)

end AlgebrasWithStructureConstants.R004035