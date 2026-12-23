import OpenTanuki.Catalogue.SignedSchoolbook
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program for the multiplication of the two-dimensional
algebra with e_1 e_1 = e_1 and e_1 e_2 = e_2 and all other products of basis vectors zero uses at
least 2 operations. -/

namespace AlgebrasWithStructureConstants.R003360

open OpenTanuki

/-- Over the complex numbers, every program for the multiplication of the two-dimensional algebra
with e_1 e_1 = e_1 and e_1 e_2 = e_2 and all other products of basis vectors zero uses at least 2
operations. -/
theorem main :
    2 ≤ StraightLine.totalComplexity (Tensor.ofProducts ℂ 2 [((0, 0), 0), ((0, 1), 1)]).bilinearPolynomial :=
  Tensor.le_totalComplexity_of_intWitnesses ℂ (Tensor.ofProducts ℤ 2 [((0, 0), 0), ((0, 1), 1)]) _ (Tensor.ofProducts_eq_cast ℂ 2 _)
    ![0, 1] ![0, 0] ![0, 1] (by decide +kernel) (by decide +kernel)

end AlgebrasWithStructureConstants.R003360
