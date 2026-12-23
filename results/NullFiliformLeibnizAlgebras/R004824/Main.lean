import OpenTanuki.Catalogue.DiagonalMinor
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the null-filiform Leibniz algebra `NF_3` has tensor
rank 2. Its first flattening has a diagonal minor of size 2, and it has a decomposition with one
term for each product `e_i e_1 = e_(i+1)`. -/

namespace NullFiliformLeibnizAlgebras.R004824

open OpenTanuki

/-- Over the complex numbers, multiplication in the null-filiform Leibniz algebra `NF_3` has tensor
rank 2. -/
theorem main :
    tensorRank (Tensor.nullFiliformLeibniz (R := ℂ) 3) = 2 := by
  exact (Tensor.rank_nullFiliformLeibniz 2).1

end NullFiliformLeibnizAlgebras.R004824
