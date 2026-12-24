import Catalogue.Support.NaturalMaps
import Catalogue.HomogeneousTransformationMatrices
import Catalogue.LinearizedPolynomialAlgebras
import Catalogue.MatrixAlgebrasOverFieldExtensions
import Catalogue.MatrixAlgebrasOverQuaternions
import Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings
import Catalogue.PrimaryMatrixCentralizerAlgebras
import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.QuasiassociativeMatrixMutations
import Catalogue.SandwichMatrixAlgebras
import Catalogue.StrictlyUpperTriangularMatrixAlgebras
import Catalogue.TwoBlockUpperTriangularMatrixAlgebras
import Catalogue.UpperTriangularMatrixAlgebras

/-! Lean definitions of the addition maps of the structured matrix algebras: M003430 (Upper triangular matrix addition), M003431 (Strictly upper triangular matrix addition), M003432 (Two-block upper triangular matrix addition), M003433 (Matrix addition over truncated polynomial rings), M003434 (Matrix addition over field extensions), M003435 (Addition in products of matrix algebras), M003436 (Addition in centralizer algebras of primary matrices), M003437 (Sandwich matrix addition), M003492 (Mutated matrix algebra addition), M003578 (Homogeneous transformation matrix addition), M003603 (Linearized polynomial addition), M003605 (Quaternion matrix addition). Each map is the polynomial
map `(x, y) ↦ x + y` in the coordinates of the basis of its algebra. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- Upper triangular matrix addition (M003430), `(x, y) ↦ x + y` in the upper triangular matrix algebras (O000101):
output coordinate `k` is `x_k + y_k` in the basis `UpperTriangularMatrixAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def upperTriangularMatrixAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin ((n * (n + 1) / 2) + (n * (n + 1) / 2))) R :=
  basisAddition (UpperTriangularMatrixAlgebras.basis n R)

/-- Strictly upper triangular matrix addition (M003431), `(x, y) ↦ x + y` in the strictly upper triangular matrix algebras (O000102):
output coordinate `k` is `x_k + y_k` in the basis `StrictlyUpperTriangularMatrixAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def strictlyUpperTriangularMatrixAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * (n - 1) / 2) → MvPolynomial (Fin ((n * (n - 1) / 2) + (n * (n - 1) / 2))) R :=
  basisAddition (StrictlyUpperTriangularMatrixAlgebras.basis n R)

/-- Two-block upper triangular matrix addition (M003432), `(x, y) ↦ x + y` in the two-block upper triangular matrix algebras (O000103):
output coordinate `k` is `x_k + y_k` in the basis `TwoBlockUpperTriangularMatrixAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def twoBlockUpperTriangularMatrixAddition (a b : ℕ) (R : Type*) [CommRing R] :
    Fin (a ^ 2 + a * b + b ^ 2) → MvPolynomial (Fin ((a ^ 2 + a * b + b ^ 2) + (a ^ 2 + a * b + b ^ 2))) R :=
  basisAddition (TwoBlockUpperTriangularMatrixAlgebras.basis a b R)

/-- Matrix addition over truncated polynomial rings (M003433), `(x, y) ↦ x + y` in the matrix algebras over truncated polynomial rings (O000104):
output coordinate `k` is `x_k + y_k` in the basis `MatrixAlgebrasOverTruncatedPolynomialRings.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def matrixAdditionOverTruncatedPolynomialRings (n d : ℕ) (R : Type*) [CommRing R] :
    Fin (d * (n * n)) → MvPolynomial (Fin ((d * (n * n)) + (d * (n * n)))) R :=
  basisAddition (MatrixAlgebrasOverTruncatedPolynomialRings.basis n d R)

/-- Matrix addition over field extensions (M003434), `(x, y) ↦ x + y` in the matrix algebras over field extensions (O000105):
output coordinate `k` is `x_k + y_k` in the basis `MatrixAlgebrasOverFieldExtensions.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def matrixAdditionOverFieldExtensions (n d : ℕ) (K : Type*) [Field K] (g : K[X]) (hdeg : g.degree ≤ d) (hcoeff : g.coeff d = 1) :
    Fin (d * (n * n)) → MvPolynomial (Fin ((d * (n * n)) + (d * (n * n)))) K :=
  basisAddition (MatrixAlgebrasOverFieldExtensions.basis n d K g hdeg hcoeff)

/-- Addition in products of matrix algebras (M003435), `(x, y) ↦ x + y` in the products of matrix algebras (O000106):
output coordinate `k` is `x_k + y_k` in the basis `ProductsOfMatrixAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInProductsOfMatrixAlgebras (k : ℕ) (n : Fin k → ℕ) (R : Type*) [CommRing R] :
    Fin (∑ l, n l * n l) → MvPolynomial (Fin ((∑ l, n l * n l) + (∑ l, n l * n l))) R :=
  basisAddition (ProductsOfMatrixAlgebras.basis k n R)

/-- Addition in centralizer algebras of primary matrices (M003436), `(x, y) ↦ x + y` in the centralizer algebras of primary matrices (O000107):
output coordinate `k` is `x_k + y_k` in the basis `PrimaryMatrixCentralizerAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def additionInCentralizerAlgebrasOfPrimaryMatrices (K : Type*) [Field K] (g : K[X]) (d r : ℕ) (parts : Fin r → ℕ) :
    Fin (d * ∑ i, ∑ j, min (parts i) (parts j)) → MvPolynomial (Fin ((d * ∑ i, ∑ j, min (parts i) (parts j)) + (d * ∑ i, ∑ j, min (parts i) (parts j)))) K :=
  basisAddition (PrimaryMatrixCentralizerAlgebras.basis K g d r parts)

/-- Sandwich matrix addition (M003437), `(x, y) ↦ x + y` in the sandwich matrix algebras (O000108):
output coordinate `k` is `x_k + y_k` in the basis `SandwichMatrixAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def sandwichMatrixAddition (a b : ℕ) (R : Type*) [CommRing R] (P : Matrix (Fin b) (Fin a) R) :
    Fin (a * b) → MvPolynomial (Fin ((a * b) + (a * b))) R :=
  basisAddition (SandwichMatrixAlgebras.basis a b R P)

/-- Mutated matrix algebra addition (M003492), `(x, y) ↦ x + y` in the mutations of full matrix algebras (O000234):
output coordinate `k` is `x_k + y_k` in the basis `QuasiassociativeMatrixMutations.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def mutatedMatrixAddition (n : ℕ) (F : Type*) [Field F] (lam : F) :
    Fin (n * n) → MvPolynomial (Fin ((n * n) + (n * n))) F :=
  basisAddition (QuasiassociativeMatrixMutations.basis n F lam)

/-- Homogeneous transformation matrix addition (M003578), `(x, y) ↦ x + y` in the homogeneous transformation matrices (O000326):
output coordinate `k` is `x_k + y_k` in the basis `HomogeneousTransformationMatrices.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def homogeneousTransformationAddition (R : Type*) [CommRing R] :
    Fin 13 → MvPolynomial (Fin (13 + 13)) R :=
  basisAddition (HomogeneousTransformationMatrices.basis R)

/-- Linearized polynomial addition (M003603), `(x, y) ↦ x + y` in the algebras of linearized polynomials (O000385):
output coordinate `k` is `x_k + y_k` in the basis `LinearizedPolynomialAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def linearizedPolynomialAddition (m : ℕ) (K : Type*) [Field K] [Fintype K] (g : K[X]) :
    Fin (m * m) → MvPolynomial (Fin ((m * m) + (m * m))) K :=
  basisAddition (LinearizedPolynomialAlgebras.basis m K g)

/-- Quaternion matrix addition (M003605), `(x, y) ↦ x + y` in the matrix algebras over the quaternions (O000410):
output coordinate `k` is `x_k + y_k` in the basis `MatrixAlgebrasOverQuaternions.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def quaternionMatrixAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin (4 * (n * n)) → MvPolynomial (Fin ((4 * (n * n)) + (4 * (n * n)))) R :=
  basisAddition (MatrixAlgebrasOverQuaternions.basis n R)

end Catalogue
