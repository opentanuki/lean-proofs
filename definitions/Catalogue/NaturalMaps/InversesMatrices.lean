import Catalogue.Basic
import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.TwoBlockUpperTriangularMatrixAlgebras

/-! Lean definitions of the inverse maps of unital associative algebras: M003611, M003612. Each is the rational map `x ↦ x⁻¹` in the coordinates
of the basis of its algebra over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- Two-block upper triangular matrix inverse (M003611), `x ↦ x⁻¹` in the two-block upper triangular matrix algebras (O000103) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def twoBlockUpperTriangularMatrixInverse (a b : ℕ) (R : Type*) [Field R] :
    Fin (a ^ 2 + a * b + b ^ 2) → StraightLine.Division.RatFun (a ^ 2 + a * b + b ^ 2) R :=
  inverseRational (TwoBlockUpperTriangularMatrixAlgebras.basis a b R)

/-- Inverse in products of matrix algebras (M003612), `x ↦ x⁻¹` in the products of matrix algebras (O000106) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def inverseInProductsOfMatrixAlgebras (k : ℕ) (n : Fin k → ℕ) (R : Type*) [Field R] :
    Fin (∑ l, n l * n l) → StraightLine.Division.RatFun (∑ l, n l * n l) R :=
  inverseRational (ProductsOfMatrixAlgebras.basis k n R)

end Catalogue
