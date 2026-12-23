import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_4 needs
exactly 3 products in a quadratic algorithm: 3 outputs are linearly independent, and evaluating the
outputs term by term uses 3 products. -/

namespace NullFiliformLeibnizAlgebras.R004831

open OpenTanuki

/-- Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_4 has
multiplicative complexity 3. -/
theorem main :
    StraightLine.multiplicativeComplexity (Tensor.nullFiliform ℂ 4).bilinearPolynomial = 3 :=
  le_antisymm
    ((Tensor.multiplicativeComplexity_le_totalComplexity _).trans
      ((Tensor.totalComplexity_le_schoolbook (Tensor.nullFiliform ℤ 4) _ (Tensor.nullFiliform_eq_cast ℂ 4)
        (Tensor.nullFiliform_zero_or_one 4)).trans (by decide +kernel)))
    (Tensor.le_multiplicativeComplexity_of_intWitnesses ℂ (Tensor.nullFiliform ℤ 4) _ (Tensor.nullFiliform_eq_cast ℂ 4)
    ![1, 2, 3]
    ![0, 1, 2]
    ![0, 0, 0]
    (by decide +kernel) (by decide +kernel))

end NullFiliformLeibnizAlgebras.R004831
