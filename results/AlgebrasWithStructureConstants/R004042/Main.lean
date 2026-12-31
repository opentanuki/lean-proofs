import Catalogue.AlgebrasWithStructureConstants
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Mathlib.Data.Complex.Basic
import OpenTanuki.Catalogue.SignedSchoolbook
import OpenTanuki.Catalogue.IntTables
import OpenTanuki.Catalogue.Hessian

namespace AlgebrasWithStructureConstants.R004042
open OpenTanuki Catalogue

theorem main  :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.AlgebrasWithStructureConstants.basis 2 ℂ (OpenTanuki.Tensor.ofProducts _ _ [((0, 0), 0), ((1, 0), 1)])) (Catalogue.AlgebrasWithStructureConstants.basis 2 ℂ (OpenTanuki.Tensor.ofProducts _ _ [((0, 0), 0), ((1, 0), 1)])) (Catalogue.AlgebrasWithStructureConstants.basis 2 ℂ (OpenTanuki.Tensor.ofProducts _ _ [((0, 0), 0), ((1, 0), 1)])) (Catalogue.structureConstantMultiplication 2 ℂ (OpenTanuki.Tensor.ofProducts _ _ [((0, 0), 0), ((1, 0), 1)]))) ≤ 2 := by
  unfold Catalogue.structureConstantMultiplication Catalogue.AlgebrasWithStructureConstants.basis
  rw [coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  exact (Tensor.totalComplexity_le_schoolbook (Tensor.ofProducts ℤ 2 [((0, 0), 0), ((1, 0), 1)]) _ (Tensor.ofProducts_eq_cast ℂ 2 _)
    (Tensor.ofProducts_zero_or_one 2 _)).trans (by decide +kernel)

end AlgebrasWithStructureConstants.R004042