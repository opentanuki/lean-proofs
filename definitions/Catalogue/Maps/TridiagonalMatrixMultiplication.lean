import Catalogue.Maps.BandMatrixMultiplication

/-! Tridiagonal matrix multiplication: M001111 (Tridiagonal matrix multiplication), band matrix
multiplication with all four bandwidths `1`. The inputs are indexed by the positions with
`|i - j| ≤ 1` and the output by the positions with `|i - k| ≤ min(2, n - 1)`, whose number the
record gives as `5n - 6` for `n ≥ 2`; the tests check it for `n = 4`. The record asks `n ≥ 2`; the
definition also covers `n = 0` and `n = 1`. -/

namespace Catalogue

/-- The product `Z = XY` of two `n × n` tridiagonal matrices over `R`, each given by its entries
`x_ij` with `|i - j| ≤ 1` in row-major order: the entries
`z_ik := ∑_{j = max(i,k)-1}^{min(i,k)+1} x_ij y_jk` with `|i - k| ≤ 2`, in row-major order. -/
def tridiagonalMatrixMultiplication (R : Type*) [CommRing R] (n : ℕ) :
    (Fin (bandPositions n 1 1).length → R) →ₗ[R] (Fin (bandPositions n 1 1).length → R) →ₗ[R]
      (Fin (bandPositions n (min (1 + 1) (n - 1)) (min (1 + 1) (n - 1))).length → R) :=
  bandMatrixMultiplication R n 1 1 1 1

end Catalogue
