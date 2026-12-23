import OpenTanuki.Catalogue.UpperTriangular
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, the tensor rank of the multiplication of upper triangular `3 ×
3` matrices is at most `10`, the number of its nonzero coefficients `E_ij E_jk = E_ik` with `i ≤ j ≤
k`. -/

namespace UpperTriangularMatrixAlgebras.R003803

open OpenTanuki

/-- Over the field with two elements, the tensor rank of upper triangular `3 × 3` matrix
multiplication is at most `10`. -/
theorem main : tensorRank (Tensor.upperTriMul 3 : Tensor _ _ _ (ZMod 2)) ≤ 10 :=
  (tensorRank_upperTriMul_le 3).trans (by decide)

end UpperTriangularMatrixAlgebras.R003803
