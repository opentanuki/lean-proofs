import OpenTanuki.Catalogue.SignedSchoolbook
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the multiplication of the two-dimensional algebra with e_1 e_1 = e_1
and e_2 e_1 = e_2 and all other products of basis vectors zero needs exactly 2 products: its two
outputs are independent products of coordinates. -/

namespace AlgebrasWithStructureConstants.R003364

open OpenTanuki

/-- Over the complex numbers, the two-dimensional algebra with e_1 e_1 = e_1 and e_2 e_1 = e_2 and
all other products of basis vectors zero has multiplicative complexity 2. -/
theorem main :
    StraightLine.multiplicativeComplexity (Tensor.ofProducts ℂ 2 [((0, 0), 0), ((1, 0), 1)]).bilinearPolynomial = 2 :=
  le_antisymm
    ((Tensor.multiplicativeComplexity_le_totalComplexity _).trans
      ((Tensor.totalComplexity_le_schoolbook (Tensor.ofProducts ℤ 2 [((0, 0), 0), ((1, 0), 1)]) _ (Tensor.ofProducts_eq_cast ℂ 2 _)
        (Tensor.ofProducts_zero_or_one 2 _)).trans (by decide +kernel)))
    (Tensor.le_multiplicativeComplexity_of_intWitnesses ℂ (Tensor.ofProducts ℤ 2 [((0, 0), 0), ((1, 0), 1)]) _ (Tensor.ofProducts_eq_cast ℂ 2 _)
      ![0, 1] ![0, 1] ![0, 0] (by decide +kernel) (by decide +kernel))

end AlgebrasWithStructureConstants.R003364
