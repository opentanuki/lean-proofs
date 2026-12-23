import Catalogue.MatrixAlgebrasOverQuaternions

/-! Checks against the records O000410 (Matrix algebras over the quaternions), M001550, M001551,
M001552, and M001553: the basis elements `e_s E_pq` and the products `(i E_12)(j E_21) = k E_11` and
`(j E_12)(i E_21) = -k E_11` that keep the order of the quaternion factors, the conjugate transpose
of `i E_12`, the product of a `1 × 2` quaternion matrix with a quaternion vector, with the expected
values computed outside Lean with the Hamilton product, and the inverse read off `L(X)⁻¹`: for
`n = 1` the quaternion inverse `x̄ / N(x)` of record M000035, and for `n = 2` the inverse
`((1/2 + 1/2 k, -1/2 i - 1/2 j), (-1/2 i - 1/2 j, 1/2 - 1/2 k))` of `((1, i), (j, 1))` over `ℚ`. -/

namespace Catalogue.Tests.MatrixAlgebrasOverQuaternions

open Catalogue OpenTanuki MvPolynomial Module Quaternion

/-- The basis element `e_s E_pq` of `M_2(ℍ_ℤ)`. -/
noncomputable abbrev e (s : Fin 4) (p q : Fin 2) : MatrixAlgebrasOverQuaternions 2 ℤ :=
  MatrixAlgebrasOverQuaternions.basis 2 ℤ (finProdFinEquiv (s, finProdFinEquiv (p, q)))

/-- The basis element of index `4s + 2p + q` is `e_s E_pq`. -/
theorem e_eq (s : Fin 4) (p q : Fin 2) : e s p q = Matrix.single p q (Quaternions.basis ℤ s) := by
  rw [e, MatrixAlgebrasOverQuaternions.basis, matrixBasisOver_apply]

/-- `(i E_12)(j E_21) = k E_11` (rows and columns from `1`). -/
example : quaternionMatrixMultiplication 2 ℤ (e 1 0 1) (e 2 1 0) = e 3 0 0 := by
  rw [quaternionMatrixMultiplication, LinearMap.mul_apply', e_eq, e_eq, e_eq,
    Matrix.single_mul_single_same]
  congr 1
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

/-- `ji = -k`. -/
theorem j_mul_i : Quaternions.basis ℤ 2 * Quaternions.basis ℤ 1 = -Quaternions.basis ℤ 3 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK]

/-- The conjugate of `i` is `-i`. -/
theorem conj_i : quaternionConjugation ℤ (Quaternions.basis ℤ 1) = -Quaternions.basis ℤ 1 := by
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK, quaternionConjugation]

/-- A matrix unit with the entry `-x` is the negative of the one with `x`. -/
theorem single_neg (p q : Fin 2) (x : Quaternions ℤ) :
    Matrix.single p q (-x) = -Matrix.single p q x := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.single_apply, Matrix.neg_apply]
  split_ifs <;> simp

/-- `(j E_12)(i E_21) = -k E_11`. -/
example : quaternionMatrixMultiplication 2 ℤ (e 2 0 1) (e 1 1 0) = -e 3 0 0 := by
  rw [quaternionMatrixMultiplication, LinearMap.mul_apply', e_eq, e_eq, e_eq,
    Matrix.single_mul_single_same, j_mul_i, single_neg]

/-- The conjugate transpose of `i E_12` is `-i E_21`. -/
example : quaternionMatrixConjugateTranspose 2 ℤ (e 1 0 1) = -e 1 1 0 := by
  rw [e_eq, e_eq, ← single_neg, ← conj_i]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [quaternionMatrixConjugateTranspose, Matrix.single_apply]
example : quaternionMatrixVectorProduct 1 2 ℤ ![1, 0, 2, -1, 3, 2, 4, 1]
    ![2, 1, 0, 1, -1, 1, 3, -2] =
    ![-6, 11, 0, 7] := by
  funext o
  obtain ⟨⟨s, p⟩, rfl⟩ := finProdFinEquiv.surjective o
  rw [quaternionMatrixVectorProduct_apply]
  fin_cases s <;> fin_cases p <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Quaternions.basis,
      QuaternionAlgebra.basisOneIJK] <;> decide

section Inverse

variable (F : Type*) [Field F]

/-- The coordinates `x_0, x_1, x_2, x_3` of the generic `1 × 1` quaternion matrix. -/
noncomputable abbrev qx (s : Fin 4) : StraightLine.Division.RatFun (4 * (1 * 1)) F :=
  StraightLine.Division.vars _ F (finProdFinEquiv (s, finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))))

/-- The squared norm `x_0² + x_1² + x_2² + x_3²`. -/
noncomputable abbrev qN : StraightLine.Division.RatFun (4 * (1 * 1)) F :=
  qx F 0 ^ 2 + qx F 1 ^ 2 + qx F 2 ^ 2 + qx F 3 ^ 2

/-- An index of `Fin (4 * 1)` is the pair of itself and `0`. -/
theorem symm_four_one (k : Fin (4 * 1)) :
    finProdFinEquiv.symm k = (Fin.cast (by norm_num) k, (0 : Fin 1)) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [finProdFinEquiv_apply_val]
  simp

/-- The squared norm of the generic quaternion is a nonzero rational function. -/
theorem qN_ne_zero : qN F ≠ 0 := by
  simp only [qN, qx, StraightLine.Division.vars, ← map_pow, ← map_add]
  rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  have e0 : finProdFinEquiv ((0 : Fin 4), finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) =
      (0 : Fin (4 * (1 * 1))) := by decide
  have e1 : ∀ s : Fin 4, s ≠ 0 →
      finProdFinEquiv (s, finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) ≠
        (0 : Fin (4 * (1 * 1))) := by
    decide
  intro h
  have h' := congrArg (MvPolynomial.eval fun i => if i = 0 then (1 : F) else 0) h
  simp only [map_add, map_pow, eval_X, e0, ite_true, map_zero, e1 1 (by decide), e1 2 (by decide),
    e1 3 (by decide), ite_false] at h'
  simp at h'

/-- The matrix `L(X)` of the generic `1 × 1` quaternion matrix. -/
noncomputable abbrev qL :
    Matrix (Fin (4 * 1)) (Fin (4 * 1)) (StraightLine.Division.RatFun (4 * (1 * 1)) F) :=
  quaternionLeftMultiplicationMatrix fun s => (Matrix.of fun p q =>
    StraightLine.Division.vars (4 * (1 * 1)) F (finProdFinEquiv (s, finProdFinEquiv (p, q))) :
      Matrix (Fin 1) (Fin 1) _)

/-- The matrix `L(x̄ / N(x))` of the quaternion inverse. -/
noncomputable abbrev qB :
    Matrix (Fin (4 * 1)) (Fin (4 * 1)) (StraightLine.Division.RatFun (4 * (1 * 1)) F) :=
  quaternionLeftMultiplicationMatrix fun s => (Matrix.of fun _ _ =>
    ![qx F 0 / qN F, -qx F 1 / qN F, -qx F 2 / qN F, -qx F 3 / qN F] s :
      Matrix (Fin 1) (Fin 1) (StraightLine.Division.RatFun (4 * (1 * 1)) F))

/-- `L(x̄ / N(x)) L(x) = 1`. -/
theorem qB_mul_qL : qB F * qL F = 1 := by
  have hN := qN_ne_zero F
  ext a b
  simp only [qB, qL, quaternionLeftMultiplicationMatrix, Matrix.mul_apply, symm_four_one,
    Matrix.of_apply]
  rw [← Fin.sum_congr' _ (by norm_num : 4 = 4 * 1), Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> simp [qN, qx] <;> field_simp <;> ring

/-- For `n = 1` the inverse is the quaternion inverse `x̄ / N(x)` of record M000035. -/
example : (fun s : Fin 4 => quaternionMatrixInverse 1 F
    (finProdFinEquiv (s, finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))))) =
      ![qx F 0 / qN F, -qx F 1 / qN F, -qx F 2 / qN F, -qx F 3 / qN F] := by
  have hinv : (qL F).det⁻¹ • (qL F).adjugate = qB F := by
    rw [← Ring.inverse_eq_inv', ← Matrix.inv_def]
    exact Matrix.inv_eq_left_inv (qB_mul_qL F)
  funext s
  simp only [quaternionMatrixInverse, quaternionMatrixInverseAt, Equiv.symm_apply_apply]
  erw [hinv]
  fin_cases s <;> simp [qB, quaternionLeftMultiplicationMatrix]

/-- `L` commutes with applying a ring homomorphism to the entries. -/
theorem quaternionLeftMultiplicationMatrix_map {S T : Type*} [CommRing S] [CommRing T] {n : ℕ}
    (f : S →+* T) (X : Fin 4 → Matrix (Fin n) (Fin n) S) :
    quaternionLeftMultiplicationMatrix (fun s => (X s).map f) =
      (quaternionLeftMultiplicationMatrix X).map f := by
  ext a b
  simp only [quaternionLeftMultiplicationMatrix, Matrix.of_apply, Matrix.map_apply]
  obtain ⟨⟨u, p⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨v, q⟩, rfl⟩ := finProdFinEquiv.surjective b
  simp only [Equiv.symm_apply_apply]
  fin_cases u <;> fin_cases v <;> simp

/-- The coordinates of the quaternion matrix `X = ((1, i), (j, 1))`. -/
abbrev qxz : Fin (4 * (2 * 2)) → ℤ := ![1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]

/-- The coordinates of `((1 + k, -i - j), (-i - j, 1 - k))`, twice the inverse of `X`. -/
abbrev qyz : Fin (4 * (2 * 2)) → ℤ := ![1, 0, 0, 1, 0, -1, -1, 0, 0, -1, -1, 0, 1, 0, 0, -1]

/-- `L(X) L(2X⁻¹) = 2` over `ℤ`. -/
theorem qL_mul_qL : quaternionLeftMultiplicationMatrix (fun s => Matrix.of fun p q =>
      qxz (finProdFinEquiv (s, finProdFinEquiv (p, q)))) *
    quaternionLeftMultiplicationMatrix (fun s => Matrix.of fun p q =>
      qyz (finProdFinEquiv (s, finProdFinEquiv (p, q)))) = Matrix.diagonal fun _ => 2 := by
  decide

/-- The rational map M001553 is `quaternionMatrixInverseAt` at the variables. At the point
`X = ((1, i), (j, 1))` over `ℚ` the formula gives
`((1/2 + 1/2 k, -1/2 i - 1/2 j), (-1/2 i - 1/2 j, 1/2 - 1/2 k))`. -/
example : quaternionMatrixInverseAt 2
    (![1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : Fin (4 * (2 * 2)) → ℚ) =
      ![1 / 2, 0, 0, 1 / 2, 0, -1 / 2, -1 / 2, 0, 0, -1 / 2, -1 / 2, 0, 1 / 2, 0, 0, -1 / 2] := by
  have hx : (![1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : Fin (4 * (2 * 2)) → ℚ) =
      fun o => (qxz o : ℚ) := by
    funext o
    fin_cases o <;> simp
  rw [hx, quaternionMatrixInverseAt_eq 2 _ (fun o => (qyz o : ℚ)) 2 two_ne_zero]
  · funext o
    fin_cases o <;> norm_num
  · have h := congrArg (fun M => M.map (Int.castRingHom ℚ)) qL_mul_qL
    simp only [Matrix.map_mul, ← quaternionLeftMultiplicationMatrix_map] at h
    rw [Matrix.diagonal_map (map_zero _)] at h
    rw [Matrix.smul_one_eq_diagonal]
    exact h.trans (by simp)

end Inverse

end Catalogue.Tests.MatrixAlgebrasOverQuaternions
