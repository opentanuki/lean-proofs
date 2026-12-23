import OpenTanuki.Catalogue.DiagonalMinor
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the null-filiform Leibniz algebra `NF_6` has tensor
rank 5. Its first flattening has a diagonal minor of size 5, and it has a decomposition with one
term for each product `e_i e_1 = e_(i+1)`. -/

namespace NullFiliformLeibnizAlgebras.R004839

open OpenTanuki

/-- Over the complex numbers, multiplication in the null-filiform Leibniz algebra `NF_6` has tensor
rank 5. -/
theorem main :
    tensorRank (Tensor.nullFiliformLeibniz (R := ℂ) 6) = 5 := by
  exact (Tensor.rank_nullFiliformLeibniz 5).1

end NullFiliformLeibnizAlgebras.R004839
