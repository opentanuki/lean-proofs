import OpenTanuki.Catalogue.SignedSchoolbook
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the multiplication of the two-dimensional algebra with e_1 e_1 = e_1
and e_2 e_1 = e_2 and all other products of basis vectors zero is computed with 2 operations, one
product for each output. -/

namespace AlgebrasWithStructureConstants.R003366

open OpenTanuki

/-- Over the complex numbers, the multiplication of the two-dimensional algebra with e_1 e_1 = e_1
and e_2 e_1 = e_2 and all other products of basis vectors zero has total complexity at most 2. -/
theorem main :
    StraightLine.totalComplexity (Tensor.ofProducts ℂ 2 [((0, 0), 0), ((1, 0), 1)]).bilinearPolynomial ≤ 2 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.ofProducts ℤ 2 [((0, 0), 0), ((1, 0), 1)]) _ (Tensor.ofProducts_eq_cast ℂ 2 _)
        (Tensor.ofProducts_zero_or_one 2 _)).trans (by decide +kernel)

end AlgebrasWithStructureConstants.R003366
