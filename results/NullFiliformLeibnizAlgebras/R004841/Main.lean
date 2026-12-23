import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_6 needs
exactly 5 products in a quadratic algorithm: 5 outputs are linearly independent, and evaluating the
outputs term by term uses 5 products. -/

namespace NullFiliformLeibnizAlgebras.R004841

open OpenTanuki

/-- Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_6 has
multiplicative complexity 5. -/
theorem main :
    StraightLine.multiplicativeComplexity (Tensor.nullFiliform ℂ 6).bilinearPolynomial = 5 :=
  le_antisymm
    ((Tensor.multiplicativeComplexity_le_totalComplexity _).trans
      ((Tensor.totalComplexity_le_schoolbook (Tensor.nullFiliform ℤ 6) _ (Tensor.nullFiliform_eq_cast ℂ 6)
        (Tensor.nullFiliform_zero_or_one 6)).trans (by decide +kernel)))
    (Tensor.le_multiplicativeComplexity_of_intWitnesses ℂ (Tensor.nullFiliform ℤ 6) _ (Tensor.nullFiliform_eq_cast ℂ 6)
    ![1, 2, 3, 4, 5]
    ![0, 1, 2, 3, 4]
    ![0, 0, 0, 0, 0]
    (by decide +kernel) (by decide +kernel))

end NullFiliformLeibnizAlgebras.R004841
