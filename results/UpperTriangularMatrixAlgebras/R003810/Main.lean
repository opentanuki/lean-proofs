import OpenTanuki.Catalogue.UpperTriangularCertificates

/-! Over the field with three elements, multiplication of upper triangular `3 × 3` matrices has
border rank at least 6. The column of the first flattening indexed by the last diagonal unit of
a matrix unit and by that matrix unit is its indicator vector, so these columns form an identity
submatrix. -/

namespace UpperTriangularMatrixAlgebras.R003810

open OpenTanuki

/-- For each matrix unit `E_ab`, the column indexed by `E_bb` and `E_ab`. -/
def cols : Fin 6 → Fin 6 × Fin 6 := ![(0, 0), (3, 1), (5, 2), (3, 3), (5, 4), (5, 5)]

/-- These columns of the first flattening form the identity matrix. -/
theorem identity_minor :
    (Tensor.flatFirst (Tensor.upperTriangularMul (R := ℤ) 3)).submatrix id cols = 1 := by
  decide +kernel

/-- Over the field with three elements, upper triangular `3 × 3` multiplication has border rank at
least 6. -/
theorem main : 6 ≤ borderRank (Tensor.upperTriangularMul (R := ZMod 3) 3) :=
  Tensor.le_borderRank_upperTriangularMul 3 cols identity_minor

end UpperTriangularMatrixAlgebras.R003810
