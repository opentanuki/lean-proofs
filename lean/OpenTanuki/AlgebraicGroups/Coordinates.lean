import OpenTanuki.AlgebraicGroups.Basic

/-! Polynomial group operations in determinant-inverse coordinates and their evaluation on
points. The adjoint action also has a rational formula in the raw matrix entries. -/

namespace OpenTanuki.AlgebraicGroups.MatrixAlgGroup

open Matrix MvPolynomial GroupTheory.Coordinates StraightLine.Division

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}

private theorem aeval_leftVariables {k : ℕ} (g : GL (Fin n) S) (y : Fin k → S) :
    (aeval (Fin.append (coordinates g) y) : MvPolynomial (Fin (n * n + 1 + k)) R →ₐ[R] S).mapMatrix
      (matrixVariables R ((Fin.castAdd k) ∘ Fin.castSucc)) = g.val := by
  rw [aeval_matrixVariables]
  ext i j
  simp only [Matrix.of_apply, Function.comp_apply, Fin.append_left, coordinates_castSucc,
    vecOfMatrix, Equiv.symm_apply_apply]

private theorem aeval_rightVariables {k : ℕ} (x : Fin k → S) (g : GL (Fin n) S) :
    (aeval (Fin.append x (coordinates g)) : MvPolynomial (Fin (k + (n * n + 1))) R →ₐ[R] S).mapMatrix
      (matrixVariables R ((Fin.natAdd k) ∘ Fin.castSucc)) = g.val := by
  rw [aeval_matrixVariables]
  ext i j
  simp only [Matrix.of_apply, Function.comp_apply, Fin.append_right, coordinates_castSucc,
    vecOfMatrix, Equiv.symm_apply_apply]

private theorem aeval_rightRawVariables {k : ℕ} (x : Fin k → S) (A : Matrix (Fin n) (Fin n) S) :
    (aeval (Fin.append x (vecOfMatrix A)) : MvPolynomial (Fin (k + n * n)) R →ₐ[R] S).mapMatrix
      (matrixVariables R (Fin.natAdd k)) = A := by
  rw [aeval_matrixVariables]
  ext i j
  simp only [Matrix.of_apply, Fin.append_right, vecOfMatrix, Equiv.symm_apply_apply]

private theorem adjugate_smul_eq_inv_val (g : GL (Fin n) S) :
    (↑(g.det⁻¹) : S) • g.val.adjugate = g⁻¹.val := by
  let B : Matrix (Fin n) (Fin n) S := (↑(g.det⁻¹) : S) • g.val.adjugate
  have h : g.val * B = 1 := by
    dsimp only [B]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    change ((↑(g.det⁻¹) : S) * (↑g.det : S)) • (1 : Matrix (Fin n) (Fin n) S) = 1
    have hd : (↑(g.det⁻¹) : S) * (↑g.det : S) = 1 := g.det.inv_val
    rw [hd, one_smul]
  calc
    B = g⁻¹.val * (g.val * B) := by rw [← mul_assoc, g.inv_mul, one_mul]
    _ = g⁻¹.val := by rw [h, mul_one]

private theorem aeval_smulMatrix {N : ℕ} (x : Fin N → S) (p : MvPolynomial (Fin N) R)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) R)) :
    (aeval x : MvPolynomial (Fin N) R →ₐ[R] S).mapMatrix (p • A) =
      aeval x p • (aeval x : MvPolynomial (Fin N) R →ₐ[R] S).mapMatrix A := by
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

/-- Multiplication of two invertible matrices in row-major determinant-inverse coordinates. -/
noncomputable def mulPoly (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n * n + 1) → MvPolynomial (Fin ((n * n + 1) + (n * n + 1))) R :=
  let d := n * n + 1
  let A := matrixVariables R ((Fin.castAdd d) ∘ Fin.castSucc)
  let B := matrixVariables R ((Fin.natAdd d) ∘ Fin.castSucc)
  Fin.lastCases (X ((Fin.last (n * n)).castAdd d) * X ((Fin.last (n * n)).natAdd d))
    (vecOfMatrix (A * B))

theorem aeval_mulPoly (g h : GL (Fin n) S) (i : Fin (n * n + 1)) :
    aeval (Fin.append (coordinates g) (coordinates h)) (mulPoly R n i) = coordinates (g * h) i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [mulPoly, Fin.lastCases_last, map_mul, aeval_X, Fin.append_left, Fin.append_right,
      coordinates_last, _root_.mul_inv_rev, Units.val_mul]
    exact mul_comm _ _
  · let d := n * n + 1
    let ev : MvPolynomial (Fin (d + d)) R →ₐ[R] S :=
      aeval (Fin.append (coordinates g) (coordinates h))
    let A := matrixVariables (n := n) R ((Fin.castAdd d) ∘ Fin.castSucc)
    let B := matrixVariables (n := n) R ((Fin.natAdd d) ∘ Fin.castSucc)
    simp only [mulPoly, Fin.lastCases_castSucc, coordinates_castSucc]
    change vecOfMatrix ((ev : _ →ₐ[R] S).mapMatrix (A * B)) j = vecOfMatrix (g.val * h.val) j
    dsimp only [ev, A, B]
    rw [map_mul, aeval_leftVariables, aeval_rightVariables]

/-- Inversion using one inverse determinant coordinate and the adjugate. -/
noncomputable def invPoly (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n * n + 1) → MvPolynomial (Fin (n * n + 1)) R :=
  let A := matrixVariables (n := n) R Fin.castSucc
  let δ : MvPolynomial (Fin (n * n + 1)) R := X (Fin.last (n * n))
  Fin.lastCases A.det (vecOfMatrix (δ • A.adjugate))

theorem aeval_invPoly (g : GL (Fin n) S) (i : Fin (n * n + 1)) :
    aeval (coordinates g) (invPoly R n i) = coordinates g⁻¹ i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [invPoly, Fin.lastCases_last, AlgHom.map_det, aeval_matrixVariables_coordinates,
      coordinates_last, map_inv, inv_inv, GeneralLinearGroup.val_det_apply]
  · let ev : MvPolynomial (Fin (n * n + 1)) R →ₐ[R] S := aeval (coordinates g)
    let A := matrixVariables (n := n) R Fin.castSucc
    let δ : MvPolynomial (Fin (n * n + 1)) R := X (Fin.last (n * n))
    simp only [invPoly, Fin.lastCases_castSucc, coordinates_castSucc]
    change vecOfMatrix ((ev : _ →ₐ[R] S).mapMatrix (δ • A.adjugate)) j =
      vecOfMatrix g⁻¹.val j
    dsimp only [ev, δ, A]
    rw [aeval_smulMatrix, AlgHom.map_adjugate, aeval_matrixVariables_coordinates, aeval_X,
      coordinates_last, adjugate_smul_eq_inv_val]

private noncomputable def conjugationMatrix (R : Type*) [CommRing R] {n N : ℕ}
    (left right : Fin (n * n) → Fin N) (δ : Fin N) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) R) :=
  let A := matrixVariables R left
  let B := matrixVariables R right
  A * B * ((X δ : MvPolynomial (Fin N) R) • A.adjugate)

private theorem aeval_conjugationMatrix {N : ℕ} (x : Fin N → S)
    (left right : Fin (n * n) → Fin N) (δ : Fin N) (g : GL (Fin n) S)
    (B : Matrix (Fin n) (Fin n) S)
    (hl : (aeval x : MvPolynomial (Fin N) R →ₐ[R] S).mapMatrix (matrixVariables R left) = g.val)
    (hr : (aeval x : MvPolynomial (Fin N) R →ₐ[R] S).mapMatrix (matrixVariables R right) = B)
    (hδ : x δ = (↑(g.det⁻¹) : S)) :
    (aeval x : MvPolynomial (Fin N) R →ₐ[R] S).mapMatrix (conjugationMatrix R left right δ) =
      g.val * B * g⁻¹.val := by
  simp only [conjugationMatrix, map_mul, aeval_smulMatrix, AlgHom.map_adjugate, hl, hr, aeval_X, hδ,
    adjugate_smul_eq_inv_val]

/-- Conjugation by the first matrix, including the inverse determinant of the second. -/
noncomputable def conjPoly (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n * n + 1) → MvPolynomial (Fin ((n * n + 1) + (n * n + 1))) R :=
  let d := n * n + 1
  Fin.lastCases (X ((Fin.last (n * n)).natAdd d))
    (vecOfMatrix (conjugationMatrix R (Fin.castAdd d ∘ Fin.castSucc)
      (Fin.natAdd d ∘ Fin.castSucc) ((Fin.last (n * n)).castAdd d)))

theorem aeval_conjPoly (g h : GL (Fin n) S) (i : Fin (n * n + 1)) :
    aeval (Fin.append (coordinates g) (coordinates h)) (conjPoly R n i) =
      coordinates (g * h * g⁻¹) i := by
  let d := n * n + 1
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have he : (g * h * g⁻¹).det = h.det := by simp [mul_assoc]
    simp only [conjPoly, Fin.lastCases_last, aeval_X, Fin.append_right, coordinates_last, he]
  · let x := Fin.append (coordinates g) (coordinates h)
    simp only [conjPoly, Fin.lastCases_castSucc, coordinates_castSucc]
    change vecOfMatrix ((aeval x : _ →ₐ[R] S).mapMatrix (conjugationMatrix R
      (Fin.castAdd d ∘ Fin.castSucc) (Fin.natAdd d ∘ Fin.castSucc) ((Fin.last (n * n)).castAdd d))) j = _
    rw [aeval_conjugationMatrix x _ _ _ g h.val (aeval_leftVariables g (coordinates h))
      (aeval_rightVariables (coordinates g) h) (by dsimp only [x]; rw [Fin.append_left, coordinates_last])]
    rfl

/-- The matrix adjoint action, with the acting matrix first and the Lie algebra coordinates second. -/
noncomputable def adjointPoly (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n * n) → MvPolynomial (Fin ((n * n + 1) + n * n)) R :=
  vecOfMatrix (conjugationMatrix R (Fin.castAdd (n * n) ∘ Fin.castSucc)
    (Fin.natAdd (n * n + 1)) ((Fin.last (n * n)).castAdd (n * n)))

theorem aeval_adjointPoly (g : GL (Fin n) S) (B : Matrix (Fin n) (Fin n) S) (i : Fin (n * n)) :
    aeval (Fin.append (coordinates g) (vecOfMatrix B)) (adjointPoly R n i) =
      vecOfMatrix (g.val * B * g⁻¹.val) i := by
  let x := Fin.append (coordinates g) (vecOfMatrix B)
  change vecOfMatrix ((aeval x : _ →ₐ[R] S).mapMatrix (conjugationMatrix R
    (Fin.castAdd (n * n) ∘ Fin.castSucc) (Fin.natAdd (n * n + 1))
    ((Fin.last (n * n)).castAdd (n * n)))) i = _
  rw [aeval_conjugationMatrix x _ _ _ g B (aeval_leftVariables g (vecOfMatrix B))
    (aeval_rightRawVariables (coordinates g) B) (by dsimp only [x]; rw [Fin.append_left, coordinates_last])]

/-- The existing general linear rational conjugation map acts on all matrices, including tangent
vectors. -/
theorem adjointRat_spec {F : Type*} [Field F] (g : GL (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) (i : Fin (n * n)) :
    let x := Fin.append (vecOfMatrix g.val) (vecOfMatrix B)
    ∃ w : RegularAt x, regularAtToRatFun x w = glConjRat n F i ∧
      regularAtEval x w = vecOfMatrix (g.val * B * g⁻¹.val) i := by
  dsimp only
  let x := Fin.append (vecOfMatrix g.val) (vecOfMatrix B)
  let q := (matrixVariables F (n := n) (Fin.castAdd (n * n))).det
  have hq : eval x q = g.val.det := by
    change eval x (matrixVariables F (n := n) (Fin.castAdd (n * n))).det = g.val.det
    rw [RingHom.map_det]
    exact congrArg Matrix.det (eval_matrixVariables_left g.val (vecOfMatrix B))
  obtain ⟨w, hw, h⟩ := regularFraction_spec x (slConjPoly n F i) q (hq.symm ▸ g.det_ne_zero)
  refine ⟨w, hw, ?_⟩
  rw [h, hq, eval_slConjPoly_matrix]
  change vecOfMatrix (g.val * B * g.val.adjugate) i / g.val.det = vecOfMatrix (g.val * B * g⁻¹.val) i
  rw [← adjugate_smul_eq_inv_val, Matrix.mul_smul]
  simp only [vecOfMatrix, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm,
    Units.val_inv_eq_inv_val, GeneralLinearGroup.val_det_apply]

end OpenTanuki.AlgebraicGroups.MatrixAlgGroup
