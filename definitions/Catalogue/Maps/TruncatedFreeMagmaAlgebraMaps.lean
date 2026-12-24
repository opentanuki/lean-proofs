import Catalogue.TruncatedFreeMagmaAlgebras
import Catalogue.Support.Hypercomplex

/-! The maps of the truncated free magma algebras: M002252 (Truncated free magma algebra
multiplication), M002253 (Truncated free magma algebra squaring), M002254 (Truncated free magma
algebra commutator), and M002255 (Truncated free magma algebra associator), on the algebra
`R{X_k}_{≤ d}` of the module `Catalogue.TruncatedFreeMagmaAlgebras`. -/

namespace Catalogue

open OpenTanuki

/-- The multiplication of `R{X_k}_{≤ d}`, the bilinear map `(x, y) ↦ xy`, which brackets two words
when their degrees add up to at most `d`. -/
noncomputable def truncatedFreeMagmaAlgebraMultiplication (k d : ℕ) (R : Type*) [CommRing R] :
    TruncatedFreeMagmaAlgebras k d R →ₗ[R] TruncatedFreeMagmaAlgebras k d R →ₗ[R]
      TruncatedFreeMagmaAlgebras k d R :=
  LinearMap.mul R (TruncatedFreeMagmaAlgebras k d R)

/-- Squaring in `R{X_k}_{≤ d}`, `x ↦ xx`: the coordinates of `xx` in the basis of words as
polynomials in the coordinates of `x`. -/
noncomputable def truncatedFreeMagmaAlgebraSquaring (k d : ℕ) (R : Type*) [CommRing R] :
    Fin (TruncatedFreeMagmaAlgebras.dim k d) → MvPolynomial (Fin (TruncatedFreeMagmaAlgebras.dim k d)) R :=
  diagonalPolynomial (TruncatedFreeMagmaAlgebras.basis k d R) (TruncatedFreeMagmaAlgebras.basis k d R)
    (LinearMap.mul R (TruncatedFreeMagmaAlgebras k d R))

/-- The commutator of `R{X_k}_{≤ d}`, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def truncatedFreeMagmaAlgebraCommutator (k d : ℕ) (R : Type*) [CommRing R] :
    TruncatedFreeMagmaAlgebras k d R →ₗ[R] TruncatedFreeMagmaAlgebras k d R →ₗ[R]
      TruncatedFreeMagmaAlgebras k d R :=
  LinearMap.mul R (TruncatedFreeMagmaAlgebras k d R) -
    (LinearMap.mul R (TruncatedFreeMagmaAlgebras k d R)).flip

/-- The associator of `R{X_k}_{≤ d}`, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def truncatedFreeMagmaAlgebraAssociator (k d : ℕ) (R : Type*) [CommRing R] :
    TruncatedFreeMagmaAlgebras k d R →ₗ[R] TruncatedFreeMagmaAlgebras k d R →ₗ[R]
      TruncatedFreeMagmaAlgebras k d R →ₗ[R] TruncatedFreeMagmaAlgebras k d R :=
  Hypercomplex.associatorMap R (TruncatedFreeMagmaAlgebras k d R)

end Catalogue
