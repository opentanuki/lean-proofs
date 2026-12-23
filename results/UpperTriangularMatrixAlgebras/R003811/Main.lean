import OpenTanuki.Catalogue.UpperTriangular
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the border rank of the multiplication of upper triangular `3
× 3` matrices is at most `10`, the number of its nonzero coefficients `E_ij E_jk = E_ik` with `i ≤ j
≤ k`. -/

namespace UpperTriangularMatrixAlgebras.R003811

open OpenTanuki

/-- Over the field with three elements, the border rank of upper triangular `3 × 3` matrix
multiplication is at most `10`. -/
theorem main : borderRank (Tensor.upperTriMul 3 : Tensor _ _ _ (ZMod 3)) ≤ 10 :=
  (borderRank_upperTriMul_le 3).trans (by decide)

end UpperTriangularMatrixAlgebras.R003811
