import OpenTanuki.Catalogue.DiagonalMinor
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the null-filiform Leibniz algebra `NF_5` has tensor
rank 4. Its first flattening has a diagonal minor of size 4, and it has a decomposition with one
term for each product `e_i e_1 = e_(i+1)`. -/

namespace NullFiliformLeibnizAlgebras.R004834

open OpenTanuki

/-- Over the complex numbers, multiplication in the null-filiform Leibniz algebra `NF_5` has tensor
rank 4. -/
theorem main :
    tensorRank (Tensor.nullFiliformLeibniz (R := ℂ) 5) = 4 := by
  exact (Tensor.rank_nullFiliformLeibniz 4).1

end NullFiliformLeibnizAlgebras.R004834
