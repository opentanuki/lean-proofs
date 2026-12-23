import OpenTanuki.Catalogue.UpperTriangularCertificates

/-! Over the field with three elements, multiplication of upper triangular `2 × 2` matrices has
border rank at least 3. The column of the first flattening indexed by the last diagonal unit of
a matrix unit and by that matrix unit is its indicator vector, so these columns form an identity
submatrix. -/

namespace UpperTriangularMatrixAlgebras.R003798

open OpenTanuki

/-- For each matrix unit `E_ab`, the column indexed by `E_bb` and `E_ab`. -/
def cols : Fin 3 → Fin 3 × Fin 3 := ![(0, 0), (2, 1), (2, 2)]

/-- These columns of the first flattening form the identity matrix. -/
theorem identity_minor :
    (Tensor.flatFirst (Tensor.upperTriangularMul (R := ℤ) 2)).submatrix id cols = 1 := by
  decide +kernel

/-- Over the field with three elements, upper triangular `2 × 2` multiplication has border rank at
least 3. -/
theorem main : 3 ≤ borderRank (Tensor.upperTriangularMul (R := ZMod 3) 2) :=
  Tensor.le_borderRank_upperTriangularMul 2 cols identity_minor

end UpperTriangularMatrixAlgebras.R003798
