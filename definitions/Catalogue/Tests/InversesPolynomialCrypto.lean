import Catalogue.NaturalMaps.InversesPolynomialCrypto
import Catalogue.Support.PolynomialCrypto

/-! Checks of the inverse maps against their records: the generic element times the element whose
coordinates are the rational inverse has the coordinates of the identity. -/

namespace Catalogue.Tests.InversesPolynomialCrypto

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The rational map of M003641 is a formal inverse for the product of O000376. -/
example  :
    coordMul AesColumnRing.basis (StraightLine.Division.RatFun 32 (ZMod 2))
      (StraightLine.Division.vars 32 (ZMod 2)) (aesColumnRingInverse ) =
      coordOne AesColumnRing.basis _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003642 is a formal inverse for the product of O000377. -/
example  :
    coordMul GhashField.basis (StraightLine.Division.RatFun 128 (ZMod 2))
      (StraightLine.Division.vars 128 (ZMod 2)) (ghashFieldInverse ) =
      coordOne GhashField.basis _ :=
  coordMul_vars_inverseRational _

end Catalogue.Tests.InversesPolynomialCrypto
