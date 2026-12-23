import OpenTanuki.Catalogue.DiagonalMinor
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the null-filiform Leibniz algebra `NF_3` has border
rank 2. Its first flattening has a diagonal minor of size 2, and it has a decomposition with one
term for each product `e_i e_1 = e_(i+1)`. -/

namespace NullFiliformLeibnizAlgebras.R004825

open OpenTanuki

/-- Over the complex numbers, multiplication in the null-filiform Leibniz algebra `NF_3` has border
rank 2. -/
theorem main :
    borderRank (Tensor.nullFiliformLeibniz (R := ℂ) 3) = 2 := by
  exact (Tensor.rank_nullFiliformLeibniz 2).2

end NullFiliformLeibnizAlgebras.R004825
