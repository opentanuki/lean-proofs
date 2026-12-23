import Catalogue.MatrixAlgebras

/-! The matrix transpose: M000636 (Matrix transpose), the linear map of `M_n(R)` that exchanges rows
and columns. -/

namespace Catalogue

/-- The transpose `(Xᵀ)_ij := x_ji` of an `n × n` matrix `X` over `R`, as a linear map of `M_n(R)`.
-/
def matrixTranspose (n : ℕ) (R : Type*) [CommRing R] :
    MatrixAlgebras n R →ₗ[R] MatrixAlgebras n R :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) R R).toLinearMap

end Catalogue
