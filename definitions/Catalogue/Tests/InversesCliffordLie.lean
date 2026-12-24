import Catalogue.NaturalMaps.InversesCliffordLie
import Catalogue.Support.PolynomialCrypto

/-! Checks of the inverse maps against their records: the generic element times the element whose
coordinates are the rational inverse has the coordinates of the identity. -/

namespace Catalogue.Tests.InversesCliffordLie

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The rational map of M003617 is a formal inverse for the product of O000126. -/
example (n : ℕ) (R : Type*) [Field R] :
    coordMul (ExteriorAlgebras.basis n R) (StraightLine.Division.RatFun (2 ^ n) R)
      (StraightLine.Division.vars (2 ^ n) R) (exteriorAlgebraInverse n R) =
      coordOne (ExteriorAlgebras.basis n R) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003618 is a formal inverse for the product of O000129. -/
example (n : ℕ) (R : Type*) [Field R] :
    coordMul (EvenExteriorAlgebras.basis n R) (StraightLine.Division.RatFun (2 ^ (n - 1)) R)
      (StraightLine.Division.vars (2 ^ (n - 1)) R) (evenExteriorAlgebraInverse n R) =
      coordOne (EvenExteriorAlgebras.basis n R) _ :=
  coordMul_vars_inverseRational _

end Catalogue.Tests.InversesCliffordLie
