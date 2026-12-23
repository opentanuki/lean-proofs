import Catalogue.MatrixAlgebras

/-! The matrix trace: M000637 (Matrix trace), the linear map from `M_n(R)` to `R`, whose output is a
vector with one coordinate. -/

namespace Catalogue

/-- The trace `tr(X) := ∑ i, x_ii` of an `n × n` matrix `X` over `R`, as a vector with one
coordinate. -/
def matrixTrace (n : ℕ) (R : Type*) [CommRing R] : MatrixAlgebras n R →ₗ[R] (Fin 1 → R) :=
  LinearMap.pi fun _ => Matrix.traceLinearMap (Fin n) R R

end Catalogue
