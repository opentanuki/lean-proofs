import Catalogue.NaturalMaps.InversesMatrices
import Catalogue.Support.PolynomialCrypto

/-! Checks of the inverse maps against their records: the generic element times the element whose
coordinates are the rational inverse has the coordinates of the identity. -/

namespace Catalogue.Tests.InversesMatrices

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The rational map of M003611 is a formal inverse for the product of O000103. -/
example (a b : ℕ) (R : Type*) [Field R] :
    coordMul (TwoBlockUpperTriangularMatrixAlgebras.basis a b R) (StraightLine.Division.RatFun (a ^ 2 + a * b + b ^ 2) R)
      (StraightLine.Division.vars (a ^ 2 + a * b + b ^ 2) R) (twoBlockUpperTriangularMatrixInverse a b R) =
      coordOne (TwoBlockUpperTriangularMatrixAlgebras.basis a b R) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003612 is a formal inverse for the product of O000106. -/
example (k : ℕ) (n : Fin k → ℕ) (R : Type*) [Field R] :
    coordMul (ProductsOfMatrixAlgebras.basis k n R) (StraightLine.Division.RatFun (∑ l, n l * n l) R)
      (StraightLine.Division.vars (∑ l, n l * n l) R) (inverseInProductsOfMatrixAlgebras k n R) =
      coordOne (ProductsOfMatrixAlgebras.basis k n R) _ :=
  coordMul_vars_inverseRational _

end Catalogue.Tests.InversesMatrices
