import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_5 needs
exactly 4 products in a quadratic algorithm: 4 outputs are linearly independent, and evaluating the
outputs term by term uses 4 products. -/

namespace NullFiliformLeibnizAlgebras.R004836

open OpenTanuki

/-- Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_5 has
multiplicative complexity 4. -/
theorem main :
    StraightLine.multiplicativeComplexity (Tensor.nullFiliform ℂ 5).bilinearPolynomial = 4 :=
  le_antisymm
    ((Tensor.multiplicativeComplexity_le_totalComplexity _).trans
      ((Tensor.totalComplexity_le_schoolbook (Tensor.nullFiliform ℤ 5) _ (Tensor.nullFiliform_eq_cast ℂ 5)
        (Tensor.nullFiliform_zero_or_one 5)).trans (by decide +kernel)))
    (Tensor.le_multiplicativeComplexity_of_intWitnesses ℂ (Tensor.nullFiliform ℤ 5) _ (Tensor.nullFiliform_eq_cast ℂ 5)
    ![1, 2, 3, 4]
    ![0, 1, 2, 3]
    ![0, 0, 0, 0]
    (by decide +kernel) (by decide +kernel))

end NullFiliformLeibnizAlgebras.R004836
