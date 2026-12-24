import Catalogue.NaturalMaps.AdditionsLieSplitSimple

/-! Checks of the addition maps of the split simple and truncated current Lie algebras against their records: the
polynomials, evaluated at the coordinates of two elements in the basis of the algebra, give the
coordinates of the sum, which is the definition in the records. -/

namespace Catalogue.Tests.AdditionsLieSplitSimple

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset
open SplitSimpleLieAlgebras

/-- The addition polynomials of M003460 give the coordinates of the sum in the basis of O000202. -/
example (Φ : CartanType) (F : Type*) [Field F] [CharZero F] (x₀ y₀ : (SplitSimpleLieAlgebras Φ F)) (i₀ : Fin (dim Φ)) :
    MvPolynomial.eval (Fin.append ((SplitSimpleLieAlgebras.basis Φ F).repr x₀) ((SplitSimpleLieAlgebras.basis Φ F).repr y₀))
      (splitSimpleLieAlgebraAddition Φ F i₀) = (SplitSimpleLieAlgebras.basis Φ F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

/-- The addition polynomials of M003461 give the coordinates of the sum in the basis of O000203. -/
example (Φ : CartanType) (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] (x₀ y₀ : (TruncatedCurrentLieAlgebras Φ ℓ F)) (i₀ : Fin (ℓ * dim Φ)) :
    MvPolynomial.eval (Fin.append ((TruncatedCurrentLieAlgebras.basis Φ ℓ F).repr x₀) ((TruncatedCurrentLieAlgebras.basis Φ ℓ F).repr y₀))
      (truncatedCurrentLieAlgebraAddition Φ ℓ F i₀) = (TruncatedCurrentLieAlgebras.basis Φ ℓ F).repr (x₀ + y₀) i₀ :=
  eval_basisAddition _ x₀ y₀ i₀

end Catalogue.Tests.AdditionsLieSplitSimple
