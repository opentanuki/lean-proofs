import OpenTanuki.Complexity.RationalTaylor
import OpenTanuki.Standard.MatrixMultiplication
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-! Polynomial multiplication in the general and special linear groups, and polynomial
inversion and conjugation in the special linear group. The general linear inverse and conjugation
are rational maps regular at all group elements. Matrices are flattened in row-major order. -/

namespace OpenTanuki.GroupTheory.Coordinates

open Matrix MvPolynomial
open StraightLine.Division

/-- The square matrix of variables with row-major coordinates selected by `label`. -/
noncomputable def matrixVariables (R : Type*) [CommSemiring R] {n N : ℕ}
    (label : Fin (n * n) → Fin N) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) R) :=
  (Matrix.mvPolynomialX (Fin n) (Fin n) R).map (rename (label ∘ finProdFinEquiv))

/-- Evaluation substitutes the selected coordinates for the matrix variables. -/
theorem eval_matrixVariables {R : Type*} [CommSemiring R] {n N : ℕ}
    (label : Fin (n * n) → Fin N) (x : Fin N → R) :
    (eval x).mapMatrix (matrixVariables R label) =
      Matrix.of (fun i j => x (label (finProdFinEquiv (i, j)))) := by
  ext i j
  simp only [matrixVariables, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
    rename_X, Function.comp_apply, eval_X, Matrix.of_apply]

/-- The initial block of matrix variables evaluates to the first matrix. -/
theorem eval_matrixVariables_left {R : Type*} [CommSemiring R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (v : Fin k → R) :
    (eval (Fin.append (vecOfMatrix A) v)).mapMatrix
      (matrixVariables R (Fin.castAdd k)) = A := by
  rw [eval_matrixVariables]
  ext i j
  simp only [Matrix.of_apply, Fin.append_left, vecOfMatrix, Equiv.symm_apply_apply]

/-- The final block of matrix variables evaluates to the second matrix. -/
theorem eval_matrixVariables_right {R : Type*} [CommSemiring R] {n k : ℕ}
    (v : Fin k → R) (A : Matrix (Fin n) (Fin n) R) :
    (eval (Fin.append v (vecOfMatrix A))).mapMatrix
      (matrixVariables R (Fin.natAdd k)) = A := by
  rw [eval_matrixVariables]
  ext i j
  simp only [Matrix.of_apply, Fin.append_right, vecOfMatrix, Equiv.symm_apply_apply]

/-- A row-major block of matrix variables evaluates to the given matrix. -/
theorem eval_matrixVariables_self {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    (eval (vecOfMatrix A)).mapMatrix (matrixVariables R id) = A := by
  rw [eval_matrixVariables]
  ext i j
  simp only [Matrix.of_apply, id_eq, vecOfMatrix, Equiv.symm_apply_apply]

/-- The row-major coordinate polynomials for multiplication of square matrices. -/
noncomputable def glMulPoly (n : ℕ) (R : Type*) [CommSemiring R] :
    Fin (n * n) → MvPolynomial (Fin (n * n + n * n)) R :=
  vecOfMatrix (matrixVariables R (Fin.castAdd (n * n)) * matrixVariables R (Fin.natAdd (n * n)))

/-- Evaluating the multiplication polynomials gives the ordinary product of two matrices. -/
theorem eval_glMulPoly_matrix {R : Type*} [CommSemiring R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (i : Fin (n * n)) :
    eval (Fin.append (vecOfMatrix A) (vecOfMatrix B)) (glMulPoly n R i) =
      vecOfMatrix (A * B) i := by
  change vecOfMatrix ((eval _).mapMatrix (_ * _)) i = _
  rw [map_mul, eval_matrixVariables_left, eval_matrixVariables_right]

/-- The matrix multiplication polynomials give the coordinates of the GL product. -/
theorem eval_glMulPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (A B : GL (Fin n) R) (i : Fin (n * n)) :
    eval (Fin.append (vecOfMatrix A.val) (vecOfMatrix B.val)) (glMulPoly n R i) =
      vecOfMatrix (A * B).val i :=
  eval_glMulPoly_matrix A.val B.val i

/-- The matrix multiplication polynomials give the coordinates of the SL product. -/
theorem eval_slMulPoly {R : Type*} [CommRing R] {n : ℕ}
    (A B : SpecialLinearGroup (Fin n) R) (i : Fin (n * n)) :
    eval (Fin.append (vecOfMatrix A.val) (vecOfMatrix B.val)) (glMulPoly n R i) =
      vecOfMatrix (A * B).val i :=
  eval_glMulPoly_matrix A.val B.val i

/-- The coordinates of the adjugate are the inverse polynomials for the special linear group. -/
noncomputable def slInvPoly (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin (n * n)) R :=
  vecOfMatrix (matrixVariables R id).adjugate

/-- Evaluating the adjugate polynomials gives the coordinates of the matrix adjugate. -/
theorem eval_slInvPoly_matrix {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i : Fin (n * n)) :
    eval (vecOfMatrix A) (slInvPoly n R i) = vecOfMatrix A.adjugate i := by
  change vecOfMatrix ((eval _).mapMatrix (matrixVariables R id).adjugate) i = _
  rw [RingHom.map_adjugate, eval_matrixVariables_self]

/-- Evaluating the inverse polynomials gives the coordinates of the SL inverse. -/
theorem eval_slInvPoly {R : Type*} [CommRing R] {n : ℕ}
    (A : SpecialLinearGroup (Fin n) R) (i : Fin (n * n)) :
    eval (vecOfMatrix A.val) (slInvPoly n R i) = vecOfMatrix A⁻¹.val i := by
  exact eval_slInvPoly_matrix A.val i

/-- The conjugation polynomials on SL send `(A, B)` to the coordinates of `A B adj(A)`. -/
noncomputable def slConjPoly (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin (n * n + n * n)) R :=
  let A := matrixVariables R (Fin.castAdd (n * n))
  let B := matrixVariables R (Fin.natAdd (n * n))
  vecOfMatrix (A * B * A.adjugate)

/-- Evaluating the conjugation numerator gives the coordinates of `A B adj(A)`. -/
theorem eval_slConjPoly_matrix {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (i : Fin (n * n)) :
    eval (Fin.append (vecOfMatrix A) (vecOfMatrix B)) (slConjPoly n R i) =
      vecOfMatrix (A * B * A.adjugate) i := by
  change vecOfMatrix ((eval _).mapMatrix ((_ * _) * (matrixVariables R _).adjugate)) i =
    vecOfMatrix (A * B * A.adjugate) i
  rw [map_mul, map_mul, RingHom.map_adjugate, eval_matrixVariables_left,
    eval_matrixVariables_right]

/-- Evaluating the conjugation polynomials gives the coordinates of `A B A⁻¹` in SL. -/
theorem eval_slConjPoly {R : Type*} [CommRing R] {n : ℕ}
    (A B : SpecialLinearGroup (Fin n) R) (i : Fin (n * n)) :
    eval (Fin.append (vecOfMatrix A.val) (vecOfMatrix B.val)) (slConjPoly n R i) =
      vecOfMatrix (A * B * A⁻¹).val i :=
  eval_slConjPoly_matrix A.val B.val i

/-- A polynomial fraction whose denominator evaluates to a nonzero value is regular at that
input, with its evaluation given by the quotient of the polynomial evaluations. -/
theorem regularFraction_spec {N : ℕ} {F : Type*} [Field F] (x : Fin N → F)
    (p q : MvPolynomial (Fin N) F) (hq : eval x q ≠ 0) :
    ∃ w : RegularAt x, regularAtToRatFun x w = algebraMap _ _ p / algebraMap _ _ q ∧
      regularAtEval x w = eval x p / eval x q := by
  let d : regularDenominators x := ⟨q, hq⟩
  let w := IsLocalization.mk' (RegularAt x) p d
  refine ⟨w, regularAtToRatFun_mk' _ _ _, (eq_div_iff hq).mpr ?_⟩
  simpa only [map_mul, regularAtEval_algebraMap] using
    congrArg (regularAtEval x) (IsLocalization.mk'_spec (RegularAt x) p d)

/-- The general linear inverse is the coordinate adjugate divided by the determinant. -/
noncomputable def glInvRat (n : ℕ) (F : Type*) [Field F] : Fin (n * n) → RatFun (n * n) F :=
  fun i => algebraMap _ _ (slInvPoly n F i) / algebraMap _ _ (matrixVariables F (n := n) id).det

private theorem eval_det_matrixVariables {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    eval (vecOfMatrix A) (matrixVariables F id).det = A.det := by
  rw [RingHom.map_det, eval_matrixVariables_self]

/-- Each general linear inverse coordinate is regular at an invertible matrix and evaluates to
that coordinate of the matrix inverse. -/
theorem glInvRat_spec {F : Type*} [Field F] {n : ℕ} (A : GL (Fin n) F) (i : Fin (n * n)) :
    ∃ w : RegularAt (vecOfMatrix A.val),
      regularAtToRatFun (vecOfMatrix A.val) w = glInvRat n F i ∧
      regularAtEval (vecOfMatrix A.val) w = vecOfMatrix A⁻¹.val i := by
  obtain ⟨w, hw, h⟩ := regularFraction_spec (vecOfMatrix A.val) (slInvPoly n F i)
    (matrixVariables F id).det (by rw [eval_det_matrixVariables]; exact A.det_ne_zero)
  refine ⟨w, hw, ?_⟩
  rw [h, eval_det_matrixVariables, eval_slInvPoly_matrix]
  rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, Ring.inverse_eq_inv]
  simp only [vecOfMatrix, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- General linear conjugation has numerator `A B adj(A)` and denominator `det(A)`. -/
noncomputable def glConjRat (n : ℕ) (F : Type*) [Field F] :
    Fin (n * n) → RatFun (n * n + n * n) F :=
  fun i => algebraMap _ _ (slConjPoly n F i) /
    algebraMap _ _ (matrixVariables F (n := n) (Fin.castAdd (n * n))).det

/-- Each general linear conjugation coordinate is regular at a pair of group elements and
evaluates to the corresponding coordinate of `A B A⁻¹`. -/
theorem glConjRat_spec {F : Type*} [Field F] {n : ℕ} (A B : GL (Fin n) F) (i : Fin (n * n)) :
    let x := Fin.append (vecOfMatrix A.val) (vecOfMatrix B.val)
    ∃ w : RegularAt x, regularAtToRatFun x w = glConjRat n F i ∧
      regularAtEval x w = vecOfMatrix (A * B * A⁻¹).val i := by
  dsimp only
  let x := Fin.append (vecOfMatrix A.val) (vecOfMatrix B.val)
  let q := (matrixVariables F (n := n) (Fin.castAdd (n * n))).det
  have hq : eval x q = A.val.det := by
    change eval x (matrixVariables F (n := n) (Fin.castAdd (n * n))).det = A.val.det
    rw [RingHom.map_det]
    exact congrArg Matrix.det (eval_matrixVariables_left A.val (vecOfMatrix B.val))
  obtain ⟨w, hw, h⟩ := regularFraction_spec x (slConjPoly n F i) q (hq.symm ▸ A.det_ne_zero)
  refine ⟨w, hw, ?_⟩
  rw [h, hq, eval_slConjPoly_matrix]
  change vecOfMatrix (A.val * B.val * A.val.adjugate) i / A.val.det =
    vecOfMatrix (A.val * B.val * ((A⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) i
  rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul]
  simp only [vecOfMatrix, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

end OpenTanuki.GroupTheory.Coordinates
