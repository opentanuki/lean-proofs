import Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings

/-! The truncated polynomial ring `R[t]/(t^d)` is a free `R`-module of rank `d` with the basis
`1, t, …, t^(d-1)`, over every commutative ring `R`. These instances make the matrix algebras
`M_n(R[t]/(t^d))` free modules of finite rank over `R`, so that their products have a tensor
rank. -/

namespace OpenTanuki.Phase1

open Catalogue

/-- `R[t]/(t^d)` is a finitely generated `R`-module, with the basis `1, t, …, t^(d-1)`. -/
noncomputable instance truncatedCoefficients_finite (d : ℕ) (R : Type*) [CommRing R] :
    Module.Finite R (TruncatedCoefficients d R) :=
  Module.Finite.of_basis (TruncatedCoefficients.basis d R)

/-- `R[t]/(t^d)` is a free `R`-module, with the basis `1, t, …, t^(d-1)`. -/
noncomputable instance truncatedCoefficients_free (d : ℕ) (R : Type*) [CommRing R] :
    Module.Free R (TruncatedCoefficients d R) :=
  Module.Free.of_basis (TruncatedCoefficients.basis d R)

end OpenTanuki.Phase1
