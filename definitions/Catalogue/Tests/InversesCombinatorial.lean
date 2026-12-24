import Catalogue.NaturalMaps.InversesCombinatorial
import Catalogue.Support.PolynomialCrypto

/-! Checks of the inverse maps against their records: the generic element times the element whose
coordinates are the rational inverse has the coordinates of the identity. -/

namespace Catalogue.Tests.InversesCombinatorial

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

/-- The rational map of M003619 is a formal inverse for the product of O000262. -/
example {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] :
    coordMul (NilcoxeterAlgebras.basis cs e F) (StraightLine.Division.RatFun d F)
      (StraightLine.Division.vars d F) (nilcoxeterInverse cs e F) =
      coordOne (NilcoxeterAlgebras.basis cs e F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003627 is a formal inverse for the product of O000286. -/
example (n : ℕ) (F : Type*) [Field F] :
    coordMul (BooleanUnionSemilatticeAlgebras.basis n F) (StraightLine.Division.RatFun (2 ^ n) F)
      (StraightLine.Division.vars (2 ^ n) F) (booleanSemilatticeInverse n F) =
      coordOne (BooleanUnionSemilatticeAlgebras.basis n F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003628 is a formal inverse for the product of O000287. -/
example (n : ℕ) (F : Type*) [Field F] :
    coordMul (CatalanMonoidAlgebras.basis n F) (StraightLine.Division.RatFun ((CatalanMonoidAlgebras.monoid n).elems.length) F)
      (StraightLine.Division.vars ((CatalanMonoidAlgebras.monoid n).elems.length) F) (catalanMonoidInverse n F) =
      coordOne (CatalanMonoidAlgebras.basis n F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003629 is a formal inverse for the product of O000288. -/
example (n : ℕ) (F : Type*) [Field F] :
    coordMul (RookMonoidAlgebras.basis n F) (StraightLine.Division.RatFun ((RookMonoidAlgebras.monoid n).elems.length) F)
      (StraightLine.Division.vars ((RookMonoidAlgebras.monoid n).elems.length) F) (rookMonoidInverse n F) =
      coordOne (RookMonoidAlgebras.basis n F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003630 is a formal inverse for the product of O000289. -/
example (n : ℕ) (F : Type*) [Field F] :
    coordMul (PlanarRookMonoidAlgebras.basis n F) (StraightLine.Division.RatFun ((PlanarRookMonoidAlgebras.monoid n).elems.length) F)
      (StraightLine.Division.vars ((PlanarRookMonoidAlgebras.monoid n).elems.length) F) (planarRookMonoidInverse n F) =
      coordOne (PlanarRookMonoidAlgebras.basis n F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003631 is a formal inverse for the product of O000290. -/
example (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    coordMul (PartialRotationMonoidAlgebras.basis n F) (StraightLine.Division.RatFun ((PartialRotationMonoidAlgebras.monoid n).elems.length) F)
      (StraightLine.Division.vars ((PartialRotationMonoidAlgebras.monoid n).elems.length) F) (partialRotationMonoidInverse n F) =
      coordOne (PartialRotationMonoidAlgebras.basis n F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003632 is a formal inverse for the product of O000292. -/
example {G : Type*} [Group G] [DecidableEq G] (n : ℕ) {m : ℕ} (eG : Fin m ≃ G) (F : Type*) [Field F] :
    coordMul (WreathRookMonoidAlgebras.basis n eG F) (StraightLine.Division.RatFun ((WreathRookMonoidAlgebras.monoid n eG).elems.length) F)
      (StraightLine.Division.vars ((WreathRookMonoidAlgebras.monoid n eG).elems.length) F) (wreathRookMonoidInverse n eG F) =
      coordOne (WreathRookMonoidAlgebras.basis n eG F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003633 is a formal inverse for the product of O000294. -/
example (n : ℕ) (F : Type*) [Field F] :
    coordMul (FreeLeftRegularBandAlgebras.basis n F) (StraightLine.Division.RatFun ((FreeLeftRegularBandAlgebras.monoid n).elems.length) F)
      (StraightLine.Division.vars ((FreeLeftRegularBandAlgebras.monoid n).elems.length) F) (freeLeftRegularBandInverse n F) =
      coordOne (FreeLeftRegularBandAlgebras.basis n F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003634 is a formal inverse for the product of O000295. -/
example (n : ℕ) (ordered : Bool) (F : Type*) [Field F] :
    coordMul (PartialTransformationMonoidAlgebras.basis n ordered F) (StraightLine.Division.RatFun ((PartialTransformationMonoidAlgebras.monoid n ordered).elems.length) F)
      (StraightLine.Division.vars ((PartialTransformationMonoidAlgebras.monoid n ordered).elems.length) F) (partialTransformationMonoidInverse n ordered F) =
      coordOne (PartialTransformationMonoidAlgebras.basis n ordered F) _ :=
  coordMul_vars_inverseRational _

/-- The rational map of M003635 is a formal inverse for the product of O000296. -/
example (n : ℕ) (F : Type*) [Field F] :
    coordMul (FullTransformationMonoidAlgebras.basis n F) (StraightLine.Division.RatFun (n ^ n) F)
      (StraightLine.Division.vars (n ^ n) F) (fullTransformationMonoidInverse n F) =
      coordOne (FullTransformationMonoidAlgebras.basis n F) _ :=
  coordMul_vars_inverseRational _

end Catalogue.Tests.InversesCombinatorial
