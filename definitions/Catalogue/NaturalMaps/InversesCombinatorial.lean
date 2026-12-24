import Catalogue.Basic
import Catalogue.BooleanUnionSemilatticeAlgebras
import Catalogue.CatalanMonoidAlgebras
import Catalogue.FreeLeftRegularBandAlgebras
import Catalogue.FullTransformationMonoidAlgebras
import Catalogue.NilcoxeterAlgebras
import Catalogue.PartialRotationMonoidAlgebras
import Catalogue.PartialTransformationMonoidAlgebras
import Catalogue.PlanarRookMonoidAlgebras
import Catalogue.RookMonoidAlgebras
import Catalogue.WreathRookMonoidAlgebras

/-! Lean definitions of the inverse maps of unital associative algebras: M003619, M003627, M003628, M003629, M003630, M003631, M003632, M003633, M003634, M003635. Each is the rational map `x ↦ x⁻¹` in the coordinates
of the basis of its algebra over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- NilCoxeter algebra inverse (M003619), `x ↦ x⁻¹` in the NilCoxeter algebras of finite Coxeter groups (O000262) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def nilcoxeterInverse {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] :
    Fin d → StraightLine.Division.RatFun d F :=
  inverseRational (NilcoxeterAlgebras.basis cs e F)

/-- Boolean union semilattice algebra inverse (M003627), `x ↦ x⁻¹` in the boolean union semilattice algebras (O000286) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def booleanSemilatticeInverse (n : ℕ) (F : Type*) [Field F] :
    Fin (2 ^ n) → StraightLine.Division.RatFun (2 ^ n) F :=
  inverseRational (BooleanUnionSemilatticeAlgebras.basis n F)

/-- Catalan monoid algebra inverse (M003628), `x ↦ x⁻¹` in the Catalan monoid algebras (O000287) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def catalanMonoidInverse (n : ℕ) (F : Type*) [Field F] :
    Fin ((CatalanMonoidAlgebras.monoid n).elems.length) → StraightLine.Division.RatFun ((CatalanMonoidAlgebras.monoid n).elems.length) F :=
  inverseRational (CatalanMonoidAlgebras.basis n F)

/-- Rook monoid algebra inverse (M003629), `x ↦ x⁻¹` in the rook monoid algebras (O000288) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def rookMonoidInverse (n : ℕ) (F : Type*) [Field F] :
    Fin ((RookMonoidAlgebras.monoid n).elems.length) → StraightLine.Division.RatFun ((RookMonoidAlgebras.monoid n).elems.length) F :=
  inverseRational (RookMonoidAlgebras.basis n F)

/-- Planar rook monoid algebra inverse (M003630), `x ↦ x⁻¹` in the planar rook monoid algebras (O000289) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def planarRookMonoidInverse (n : ℕ) (F : Type*) [Field F] :
    Fin ((PlanarRookMonoidAlgebras.monoid n).elems.length) → StraightLine.Division.RatFun ((PlanarRookMonoidAlgebras.monoid n).elems.length) F :=
  inverseRational (PlanarRookMonoidAlgebras.basis n F)

/-- Partial rotation monoid algebra inverse (M003631), `x ↦ x⁻¹` in the partial rotation monoid algebras (O000290) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def partialRotationMonoidInverse (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    Fin ((PartialRotationMonoidAlgebras.monoid n).elems.length) → StraightLine.Division.RatFun ((PartialRotationMonoidAlgebras.monoid n).elems.length) F :=
  inverseRational (PartialRotationMonoidAlgebras.basis n F)

/-- Wreath rook monoid algebra inverse (M003632), `x ↦ x⁻¹` in the wreath rook monoid algebras (O000292) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def wreathRookMonoidInverse {G : Type*} [Group G] [DecidableEq G] (n : ℕ) {m : ℕ} (eG : Fin m ≃ G) (F : Type*) [Field F] :
    Fin ((WreathRookMonoidAlgebras.monoid n eG).elems.length) → StraightLine.Division.RatFun ((WreathRookMonoidAlgebras.monoid n eG).elems.length) F :=
  inverseRational (WreathRookMonoidAlgebras.basis n eG F)

/-- Free left regular band algebra inverse (M003633), `x ↦ x⁻¹` in the free left regular band algebras (O000294) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def freeLeftRegularBandInverse (n : ℕ) (F : Type*) [Field F] :
    Fin ((FreeLeftRegularBandAlgebras.monoid n).elems.length) → StraightLine.Division.RatFun ((FreeLeftRegularBandAlgebras.monoid n).elems.length) F :=
  inverseRational (FreeLeftRegularBandAlgebras.basis n F)

/-- Partial transformation monoid algebra inverse (M003634), `x ↦ x⁻¹` in the partial transformation monoid algebras (O000295) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def partialTransformationMonoidInverse (n : ℕ) (ordered : Bool) (F : Type*) [Field F] :
    Fin ((PartialTransformationMonoidAlgebras.monoid n ordered).elems.length) → StraightLine.Division.RatFun ((PartialTransformationMonoidAlgebras.monoid n ordered).elems.length) F :=
  inverseRational (PartialTransformationMonoidAlgebras.basis n ordered F)

/-- Full transformation monoid algebra inverse (M003635), `x ↦ x⁻¹` in the full transformation monoid algebras (O000296) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def fullTransformationMonoidInverse (n : ℕ) (F : Type*) [Field F] :
    Fin (n ^ n) → StraightLine.Division.RatFun (n ^ n) F :=
  inverseRational (FullTransformationMonoidAlgebras.basis n F)

end Catalogue
