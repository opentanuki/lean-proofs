import Catalogue.NaturalMaps.InversesHopfQuiverLocal
import Catalogue.Support.PolynomialCrypto

/-! Checks of the inverse maps against their records: the generic element times the element whose
coordinates are the rational inverse has the coordinates of the identity. -/

namespace Catalogue.Tests.InversesHopfQuiverLocal

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The rational map of M003613 is a formal inverse for the product of O000116. -/
example (n : ℕ) (R : Type*) [Field R] :
    coordMul (TruncatedUnitaryConvolutionAlgebras.basis n R) (StraightLine.Division.RatFun n R)
      (StraightLine.Division.vars n R) (truncatedUnitaryConvolutionInverse n R) =
      coordOne (TruncatedUnitaryConvolutionAlgebras.basis n R) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003614 is a formal inverse for the product of O000122. -/
example (n : ℕ) (K : Type*) [Field K] (q : K) :
    coordMul (QuantumCompleteIntersections.basis n K q) (StraightLine.Division.RatFun (n * n) K)
      (StraightLine.Division.vars (n * n) K) (quantumCompleteIntersectionInverse n K q) =
      coordOne (QuantumCompleteIntersections.basis n K q) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003620 is a formal inverse for the product of O000265. -/
example (v a : ℕ) (s t : Fin a → Fin v) (F : Type*) [Field F] :
    coordMul (RadicalSquareZeroPathAlgebras.basis v a s t F) (StraightLine.Division.RatFun (v + a) F)
      (StraightLine.Division.vars (v + a) F) (radicalSquareZeroPathInverse v a s t F) =
      coordOne (RadicalSquareZeroPathAlgebras.basis v a s t F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003621 is a formal inverse for the product of O000268. -/
example (r m : ℕ) (F : Type*) [Field F] :
    coordMul (SymmetricNakayamaAlgebras.basis r m F) (StraightLine.Division.RatFun (r * (m * r + 1)) F)
      (StraightLine.Division.vars (r * (m * r + 1)) F) (symmetricNakayamaInverse r m F) =
      coordOne (SymmetricNakayamaAlgebras.basis r m F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003622 is a formal inverse for the product of O000269. -/
example {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj] (F : Type*) [Field F] :
    coordMul (ZigzagAlgebras.basis Γ F) (StraightLine.Division.RatFun (2 * v + 2 * #Γ.edgeFinset) F)
      (StraightLine.Division.vars (2 * v + 2 * #Γ.edgeFinset) F) (zigzagInverse Γ F) =
      coordOne (ZigzagAlgebras.basis Γ F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003623 is a formal inverse for the product of O000270. -/
example (F : Type*) [Field F] :
    coordMul (ErdmannSchrollAlgebra.basis F) (StraightLine.Division.RatFun 11 F)
      (StraightLine.Division.vars 11 F) (erdmannSchrollInverse F) =
      coordOne (ErdmannSchrollAlgebra.basis F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003624 is a formal inverse for the product of O000273. -/
example (F : Type*) [Field F] :
    coordMul (FominKirillovAlgebras.basis F) (StraightLine.Division.RatFun 12 F)
      (StraightLine.Division.vars 12 F) (fominKirillovInverse F) =
      coordOne (FominKirillovAlgebras.basis F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003625 is a formal inverse for the product of O000277. -/
example (n : ℕ) (F : Type*) [Field F] :
    coordMul (ExteriorBosonizationHopfAlgebras.basis n F) (StraightLine.Division.RatFun (2 ^ (n + 1)) F)
      (StraightLine.Division.vars (2 ^ (n + 1)) F) (exteriorBosonizationInverse n F) =
      coordOne (ExteriorBosonizationHopfAlgebras.basis n F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003626 is a formal inverse for the product of O000278. -/
example (n : ℕ) (F : Type*) [Field F] (ζ : F) (hζ : IsPrimitiveRoot ζ n) :
    coordMul (TaftAlgebras.basis n F ζ hζ) (StraightLine.Division.RatFun (n * n) F)
      (StraightLine.Division.vars (n * n) F) (taftInverse n F ζ hζ) =
      coordOne (TaftAlgebras.basis n F ζ hζ) _ :=
  coordMul_vars_inverseRational _

end Catalogue.Tests.InversesHopfQuiverLocal
