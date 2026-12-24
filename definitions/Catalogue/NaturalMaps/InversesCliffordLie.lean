import Catalogue.Basic
import Catalogue.EvenExteriorAlgebras
import Catalogue.ExteriorAlgebras

/-! Lean definitions of the inverse maps of unital associative algebras: M003617, M003618. Each is the rational map `x ↦ x⁻¹` in the coordinates
of the basis of its algebra over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- Exterior algebra inverse (M003617), `x ↦ x⁻¹` in the exterior algebras (O000126) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def exteriorAlgebraInverse (n : ℕ) (R : Type*) [Field R] :
    Fin (2 ^ n) → StraightLine.Division.RatFun (2 ^ n) R :=
  inverseRational (ExteriorAlgebras.basis n R)

/-- Even exterior algebra inverse (M003618), `x ↦ x⁻¹` in the even exterior algebras (O000129) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def evenExteriorAlgebraInverse (n : ℕ) (R : Type*) [Field R] :
    Fin (2 ^ (n - 1)) → StraightLine.Division.RatFun (2 ^ (n - 1)) R :=
  inverseRational (EvenExteriorAlgebras.basis n R)

end Catalogue
