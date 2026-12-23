import OpenTanuki.Catalogue.UpperTriangular
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the border rank of the multiplication of upper triangular `2 ×
2` matrices is at most `4`, the number of its nonzero coefficients `E_ij E_jk = E_ik` with `i ≤ j ≤
k`. -/

namespace UpperTriangularMatrixAlgebras.R003794

open OpenTanuki

/-- Over the field with two elements, the border rank of upper triangular `2 × 2` matrix
multiplication is at most `4`. -/
theorem main : borderRank (Tensor.upperTriMul 2 : Tensor _ _ _ (ZMod 2)) ≤ 4 :=
  (borderRank_upperTriMul_le 2).trans (by decide)

end UpperTriangularMatrixAlgebras.R003794
