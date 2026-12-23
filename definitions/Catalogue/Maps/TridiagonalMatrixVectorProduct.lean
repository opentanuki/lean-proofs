import Catalogue.Maps.BandMatrixVectorProduct

/-! The tridiagonal matrix-vector product: M001110 (Tridiagonal matrix-vector product), the band
matrix-vector product with both bandwidths `1`. The first input is indexed by the positions with
`|i - j| ≤ 1`, whose number the record gives as `3n - 2`; the tests check it for `n = 4`. The
record asks `n ≥ 2`; the definition also covers `n = 0` and `n = 1`. -/

namespace Catalogue

/-- The product `w := Av` of an `n × n` tridiagonal matrix `A` over `R`, given by its entries `a_ij`
with `|i - j| ≤ 1` in row-major order, and a vector `v ∈ R^n`:
`w_i := a_{i,i-1} v_{i-1} + a_ii v_i + a_{i,i+1} v_{i+1}`, with the terms outside the matrix read as
`0`. -/
def tridiagonalMatrixVectorProduct (R : Type*) [CommRing R] (n : ℕ) :
    (Fin (bandPositions n 1 1).length → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  bandMatrixVectorProduct R n 1 1

end Catalogue
