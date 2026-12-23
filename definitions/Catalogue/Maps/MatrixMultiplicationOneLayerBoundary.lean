import Catalogue.MatrixAlgebras
import OpenTanuki.Catalogue.OneLayerBoundary

/-! The one-layer boundary of matrix multiplication: M000102 (One-layer boundary of matrix
multiplication), the bilinear map of the library's tensor `Tensor.oneLayerBoundary`. -/

namespace Catalogue

open OpenTanuki

/-- The one-layer boundary `S_λ` of the product of an `(a+1) × (b+1)` matrix `X` and a
`(b+1) × (c+1)` matrix `Y` over `R`, all in row-major order: it keeps each term `x_ij y_jk` of `XY`
in which at least one of `i`, `j`, `k` is the last index and multiplies the term in which all three
are last by `λ`. Writing `X = ((X_0, x), (uᵀ, α))` and `Y = ((Y_0, w), (vᵀ, β))` in blocks, with
`X_0` of size `a × b`, `Y_0` of size `b × c`, `x ∈ R^a`, `u, w ∈ R^b`, `v ∈ R^c`, and
`α, β ∈ R`, the output is `Z = ((x vᵀ, X_0 w + β x), (uᵀ Y_0 + α vᵀ, uᵀ w + λ α β))`. -/
def matrixMultiplicationOneLayerBoundary (R : Type*) [CommRing R] (a b c : ℕ) (lam : R) :
    (Fin ((a + 1) * (b + 1)) → R) →ₗ[R] (Fin ((b + 1) * (c + 1)) → R) →ₗ[R]
      (Fin ((a + 1) * (c + 1)) → R) :=
  tensorBilin (Tensor.oneLayerBoundary R a b c lam)

end Catalogue
