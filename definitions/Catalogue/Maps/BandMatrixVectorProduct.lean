import Catalogue.Maps.SparseMatrixVectorProduct

/-! The band matrix-vector product: M001108 (Band matrix-vector product), the sparse matrix-vector
product whose support is the band `i - p ≤ j ≤ i + q` in row-major order. The first input is indexed
by the positions of the band, `bandPositions n p q`. For `p, q ≤ n - 1` the record gives their
number as `n (p + q + 1) - p (p + 1) / 2 - q (q + 1) / 2`; the tests check this count for `n = 4`,
`p = 1`, and `q = 2`. The record asks `p ≤ n - 1` and `q ≤ n - 1`; the definition takes any
bandwidths. -/

namespace Catalogue

/-- The product `w := Av` of an `n × n` band matrix `A` over `R` with lower bandwidth `p` and upper
bandwidth `q`, given by its entries `a_ij` with `i - p ≤ j ≤ i + q` in row-major order, and a vector
`v ∈ R^n`: `w_i := ∑_{j = max(1, i-p)}^{min(n, i+q)} a_ij v_j`. -/
def bandMatrixVectorProduct (R : Type*) [CommRing R] (n p q : ℕ) :
    (Fin (bandPositions n p q).length → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  sparseMatrixVectorProduct R n n _ (bandPositions n p q).get

end Catalogue
