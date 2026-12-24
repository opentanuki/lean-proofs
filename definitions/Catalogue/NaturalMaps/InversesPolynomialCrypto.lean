import Catalogue.Basic
import Catalogue.AesColumnRing
import Catalogue.GhashField

/-! Lean definitions of the inverse maps of unital associative algebras: M003641, M003642. Each is the rational map `x ↦ x⁻¹` in the coordinates
of the basis of its algebra over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- AES column ring inverse (M003641), `x ↦ x⁻¹` in the AES column ring (O000376) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def aesColumnRingInverse  :
    Fin 32 → StraightLine.Division.RatFun 32 (ZMod 2) :=
  inverseRational AesColumnRing.basis

/-- GHASH field inverse (M003642), `x ↦ x⁻¹` in the GHASH field (O000377) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def ghashFieldInverse  :
    Fin 128 → StraightLine.Division.RatFun 128 (ZMod 2) :=
  inverseRational GhashField.basis

end Catalogue
