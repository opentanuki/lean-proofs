import Catalogue.MatrixAlgebras

/-! The matrix commutator: M000635 (Matrix commutator), the bilinear map `(X, Y) ↦ XY - YX` of
`M_n(R)`. -/

namespace Catalogue

/-- The commutator `[X, Y] := XY - YX` of two `n × n` matrices over `R`. -/
noncomputable def matrixCommutator (n : ℕ) (R : Type*) [CommRing R] :
    MatrixAlgebras n R →ₗ[R] MatrixAlgebras n R →ₗ[R] MatrixAlgebras n R :=
  LinearMap.mul R (MatrixAlgebras n R) - (LinearMap.mul R (MatrixAlgebras n R)).flip

end Catalogue
