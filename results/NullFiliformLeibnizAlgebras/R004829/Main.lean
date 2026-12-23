import OpenTanuki.Catalogue.DiagonalMinor
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the null-filiform Leibniz algebra `NF_4` has tensor
rank 3. Its first flattening has a diagonal minor of size 3, and it has a decomposition with one
term for each product `e_i e_1 = e_(i+1)`. -/

namespace NullFiliformLeibnizAlgebras.R004829

open OpenTanuki

/-- Over the complex numbers, multiplication in the null-filiform Leibniz algebra `NF_4` has tensor
rank 3. -/
theorem main :
    tensorRank (Tensor.nullFiliformLeibniz (R := ℂ) 4) = 3 := by
  exact (Tensor.rank_nullFiliformLeibniz 3).1

end NullFiliformLeibnizAlgebras.R004829
