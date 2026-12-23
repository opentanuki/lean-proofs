import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_3 needs
exactly 2 products in a quadratic algorithm: 2 outputs are linearly independent, and evaluating the
outputs term by term uses 2 products. -/

namespace NullFiliformLeibnizAlgebras.R004826

open OpenTanuki

/-- Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_3 has
multiplicative complexity 2. -/
theorem main :
    StraightLine.multiplicativeComplexity (Tensor.nullFiliform ℂ 3).bilinearPolynomial = 2 :=
  le_antisymm
    ((Tensor.multiplicativeComplexity_le_totalComplexity _).trans
      ((Tensor.totalComplexity_le_schoolbook (Tensor.nullFiliform ℤ 3) _ (Tensor.nullFiliform_eq_cast ℂ 3)
        (Tensor.nullFiliform_zero_or_one 3)).trans (by decide +kernel)))
    (Tensor.le_multiplicativeComplexity_of_intWitnesses ℂ (Tensor.nullFiliform ℤ 3) _ (Tensor.nullFiliform_eq_cast ℂ 3)
    ![1, 2]
    ![0, 1]
    ![0, 0]
    (by decide +kernel) (by decide +kernel))

end NullFiliformLeibnizAlgebras.R004826
