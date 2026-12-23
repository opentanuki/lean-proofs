import OpenTanuki.Catalogue.UpperTriangularCertificates

/-! Over the field with three elements, multiplication of upper triangular `4 × 4` matrices has
border rank at least 10. The column of the first flattening indexed by the last diagonal unit of
a matrix unit and by that matrix unit is its indicator vector, so these columns form an identity
submatrix. -/

namespace UpperTriangularMatrixAlgebras.R003822

open OpenTanuki

/-- For each matrix unit `E_ab`, the column indexed by `E_bb` and `E_ab`. -/
def cols : Fin 10 → Fin 10 × Fin 10 := ![(0, 0), (4, 1), (7, 2), (9, 3), (4, 4), (7, 5), (9, 6), (7, 7), (9, 8), (9, 9)]

/-- These columns of the first flattening form the identity matrix. -/
theorem identity_minor :
    (Tensor.flatFirst (Tensor.upperTriangularMul (R := ℤ) 4)).submatrix id cols = 1 := by
  decide +kernel

/-- Over the field with three elements, upper triangular `4 × 4` multiplication has border rank at
least 10. -/
theorem main : 10 ≤ borderRank (Tensor.upperTriangularMul (R := ZMod 3) 4) :=
  Tensor.le_borderRank_upperTriangularMul 4 cols identity_minor

end UpperTriangularMatrixAlgebras.R003822
