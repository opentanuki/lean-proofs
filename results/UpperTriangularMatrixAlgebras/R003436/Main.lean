import OpenTanuki.Catalogue.UpperTriangular
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the border rank of the multiplication of upper triangular `3 × 3`
matrices is at most `10`, the number of its nonzero coefficients `E_ij E_jk = E_ik` with `i ≤ j ≤
k`. -/

namespace UpperTriangularMatrixAlgebras.R003436

open OpenTanuki

/-- Over the complex numbers, the border rank of upper triangular `3 × 3` matrix multiplication is
at most `10`. -/
theorem main : borderRank (Tensor.upperTriMul 3 : Tensor _ _ _ ℂ) ≤ 10 :=
  (borderRank_upperTriMul_le 3).trans (by decide)

end UpperTriangularMatrixAlgebras.R003436
