import OpenTanuki.Catalogue.UpperTriangularCertificates

/-! Over the field with three elements, multiplication of upper triangular `5 × 5` matrices has
border rank at least 15. The column of the first flattening indexed by the last diagonal unit of
a matrix unit and by that matrix unit is its indicator vector, so these columns form an identity
submatrix. -/

namespace UpperTriangularMatrixAlgebras.R003834

open OpenTanuki

/-- For each matrix unit `E_ab`, the column indexed by `E_bb` and `E_ab`. -/
def cols : Fin 15 → Fin 15 × Fin 15 := ![(0, 0), (5, 1), (9, 2), (12, 3), (14, 4), (5, 5), (9, 6), (12, 7), (14, 8), (9, 9), (12, 10), (14, 11), (12, 12), (14, 13), (14, 14)]

/-- These columns of the first flattening form the identity matrix. -/
theorem identity_minor :
    (Tensor.flatFirst (Tensor.upperTriangularMul (R := ℤ) 5)).submatrix id cols = 1 := by
  decide +kernel

/-- Over the field with three elements, upper triangular `5 × 5` multiplication has border rank at
least 15. -/
theorem main : 15 ≤ borderRank (Tensor.upperTriangularMul (R := ZMod 3) 5) :=
  Tensor.le_borderRank_upperTriangularMul 5 cols identity_minor

end UpperTriangularMatrixAlgebras.R003834
