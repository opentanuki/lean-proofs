import Catalogue.Support.Matrices
import OpenTanuki.Catalogue.StructuredProducts

/-! Band matrix multiplication: M001109 (Band matrix multiplication), the bilinear map of the
library's `Structured.productTensor` for the positions of the two bands and of the band of the
product, each in row-major order. The inputs and the output are indexed by the positions of their
bands, `bandPositions`, whose numbers the record gives as `n(p + q + 1) - p(p + 1)/2 - q(q + 1)/2`
for bandwidths at most `n - 1`. The record asks `p, q, r, s ≤ n - 1`; the definition takes any
bandwidths. -/

namespace Catalogue

open OpenTanuki

/-- The product `Z = XY` of an `n × n` band matrix `X` with lower and upper bandwidths `p` and `q`
and an `n × n` band matrix `Y` with lower and upper bandwidths `r` and `s` over `R`, each given by
its entries in its band in row-major order: the entries `z_ik := ∑ j, x_ij y_jk` in the band
`-P ≤ k - i ≤ Q` of the product, `P := min(p + r, n - 1)` and `Q := min(q + s, n - 1)`, in row-major
order. -/
def bandMatrixMultiplication (R : Type*) [CommRing R] (n p q r s : ℕ) :
    (Fin (bandPositions n p q).length → R) →ₗ[R] (Fin (bandPositions n r s).length → R) →ₗ[R]
      (Fin (bandPositions n (min (p + r) (n - 1)) (min (q + s) (n - 1))).length → R) :=
  tensorBilin (Structured.productTensor R (bandPositions n p q) 0 (bandPositions n r s) 0
    (bandPositions n (min (p + r) (n - 1)) (min (q + s) (n - 1))))

end Catalogue
