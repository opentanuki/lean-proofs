import Catalogue.AlgebrasWithStructureConstants
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Mathlib.Data.Complex.Basic
import OpenTanuki.Catalogue.SignedSchoolbook
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Catalogue.Hessian

namespace AlgebrasWithStructureConstants.R004041
open OpenTanuki Catalogue

theorem main  :
    2 ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.AlgebrasWithStructureConstants.basis 2 ℂ (OpenTanuki.Tensor.ofProducts _ _ [((0, 0), 0), ((1, 0), 1)])) (Catalogue.AlgebrasWithStructureConstants.basis 2 ℂ (OpenTanuki.Tensor.ofProducts _ _ [((0, 0), 0), ((1, 0), 1)])) (Catalogue.AlgebrasWithStructureConstants.basis 2 ℂ (OpenTanuki.Tensor.ofProducts _ _ [((0, 0), 0), ((1, 0), 1)])) (Catalogue.structureConstantMultiplication 2 ℂ (OpenTanuki.Tensor.ofProducts _ _ [((0, 0), 0), ((1, 0), 1)]))) := by
  unfold Catalogue.structureConstantMultiplication Catalogue.AlgebrasWithStructureConstants.basis
  rw [coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  exact (Tensor.le_multiplicativeComplexity_of_intWitnesses ℂ (Tensor.ofProducts ℤ 2 [((0, 0), 0), ((1, 0), 1)]) _
      (Tensor.ofProducts_eq_cast ℂ 2 _) ![0, 1] ![0, 1] ![0, 0] (by decide +kernel) (by decide +kernel)).trans
      (Tensor.multiplicativeComplexity_le_totalComplexity _)

end AlgebrasWithStructureConstants.R004041