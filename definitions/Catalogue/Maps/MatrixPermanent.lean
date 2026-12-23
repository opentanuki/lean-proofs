import Catalogue.MatrixAlgebras
import Mathlib.LinearAlgebra.Matrix.Permanent

/-! The matrix permanent: M001100 (Matrix permanent), a polynomial in the entries of the matrix,
defined through Mathlib's `Matrix.permanent`; `matrixPermanent_eq` writes it as the record's sum
over permutations. -/

namespace Catalogue

open OpenTanuki MvPolynomial

/-- The permanent `perm(X) := ∑_π ∏ i, x_iπ(i)` of an `n × n` matrix `X` over `R`, as a polynomial
in its entries in row-major order, with one output coordinate. -/
noncomputable def matrixPermanent (n : ℕ) (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin (n * n)) R :=
  fun _ => (Matrix.of fun i j => X (finProdFinEquiv (i, j))).permanent

/-- The permanent is the sum over the permutations `π` of `∏ i, x_iπ(i)`. -/
theorem matrixPermanent_eq (n : ℕ) (R : Type*) [CommRing R] (o : Fin 1) :
    matrixPermanent n R o =
      ∑ π : Equiv.Perm (Fin n), ∏ i, (X (finProdFinEquiv (i, π i)) : MvPolynomial _ R) := by
  rw [matrixPermanent, ← Matrix.permanent_transpose]
  rfl

end Catalogue
