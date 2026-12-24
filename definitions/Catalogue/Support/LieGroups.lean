import OpenTanuki.GroupTheory.Coordinates.Linear
import Catalogue.BorelSubgroups
import Catalogue.UnitriangularGroups

/-! Evaluation lemmas shared by the definitions and tests of the Lie group records of the catalogue:
evaluating a matrix of variables entry by entry. -/

namespace Catalogue.LieGroups

open OpenTanuki MvPolynomial GroupTheory.Coordinates

/-- An entry of a matrix of variables evaluates to the coordinate that its label selects. -/
@[simp] theorem eval_matrixVariables_apply {R : Type*} [CommSemiring R] {n N : ℕ}
    (label : Fin (n * n) → Fin N) (x : Fin N → R) (i j : Fin n) :
    eval x (matrixVariables R label i j) = x (label (finProdFinEquiv (i, j))) := by
  simp only [matrixVariables, Matrix.map_apply, Matrix.mvPolynomialX_apply, rename_X,
    Function.comp_apply, eval_X]

/-- Evaluating the row-major flattening of a matrix of polynomials evaluates every entry. -/
theorem eval_vecOfMatrix {R : Type*} [CommSemiring R] {σ : Type*} {n : ℕ} (x : σ → R)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (k : Fin (n * n)) :
    eval x (vecOfMatrix M k) = vecOfMatrix ((eval x).mapMatrix M) k :=
  rfl

/-- Evaluation commutes with scaling a matrix of polynomials by a polynomial. -/
theorem eval_mapMatrix_smul {R : Type*} [CommSemiring R] {σ : Type*} {n : ℕ} (x : σ → R)
    (c : MvPolynomial σ R) (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) :
    (eval x).mapMatrix (c • M) = eval x c • (eval x).mapMatrix M := by
  ext i j
  simp

/-- Evaluation commutes with taking an entry of the adjugate of a matrix of polynomials. -/
theorem eval_adjugate_apply {R : Type*} [CommRing R] {σ : Type*} {n : ℕ} (x : σ → R)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (i j : Fin n) :
    eval x (M.adjugate i j) = ((eval x).mapMatrix M).adjugate i j := by
  rw [← RingHom.map_adjugate]
  rfl

/-- Evaluation commutes with transposing a matrix of polynomials. -/
theorem eval_mapMatrix_transpose {R : Type*} [CommSemiring R] {σ : Type*} {n : ℕ} (x : σ → R)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) :
    (eval x).mapMatrix M.transpose = ((eval x).mapMatrix M).transpose :=
  rfl

/-- Evaluation commutes with taking the entries on and above the diagonal. -/
theorem eval_upperEntries {R : Type*} [CommSemiring R] {σ : Type*} {n : ℕ} (x : σ → R)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (k : Fin (n * (n + 1) / 2)) :
    eval x (upperEntries n M k) = upperEntries n ((eval x).mapMatrix M) k :=
  rfl

/-- Evaluation commutes with taking the entries above the diagonal. -/
theorem eval_strictEntries {R : Type*} [CommSemiring R] {σ : Type*} {n : ℕ} (x : σ → R)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (k : Fin (n * (n - 1) / 2)) :
    eval x (strictEntries n M k) = strictEntries n ((eval x).mapMatrix M) k :=
  rfl

/-- An upper triangular matrix of variables evaluates to the upper triangular matrix of the selected
coordinates. -/
theorem eval_upperVariables {R : Type*} [CommRing R] {n N : ℕ}
    (label : Fin (n * (n + 1) / 2) → Fin N) (x : Fin N → R) :
    (eval x).mapMatrix (upperVariables R label) = upperOfCoords n fun a => x (label a) := by
  ext i j
  simp only [upperVariables, upperOfCoords, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply]
  split_ifs <;> simp

theorem eval_upperVariables_apply {R : Type*} [CommRing R] {n N : ℕ}
    (label : Fin (n * (n + 1) / 2) → Fin N) (x : Fin N → R) (i j : Fin n) :
    eval x (upperVariables R label i j) = upperOfCoords n (fun a => x (label a)) i j := by
  rw [← eval_upperVariables label x]; rfl

/-- A strictly upper triangular matrix of polynomials evaluates entrywise. -/
theorem eval_strictOfCoords {R : Type*} [CommSemiring R] {σ : Type*} {n : ℕ} (x : σ → R)
    (y : Fin (n * (n - 1) / 2) → MvPolynomial σ R) :
    (eval x).mapMatrix (strictOfCoords n y) = strictOfCoords n fun a => eval x (y a) := by
  ext i j
  simp only [strictOfCoords, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

end Catalogue.LieGroups
