import OpenTanuki.GroupTheory.Coordinates.Linear
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Basic.Complex.BigOperators

/-! Coordinate polynomials for matrix groups preserving a bilinear form.
For an invertible form matrix `B`, `B⁻¹ Aᵀ B` gives the inverse of an isometry.
The symplectic specialization uses Mathlib's form `Matrix.J` indexed in block order.
The unitary group operations are polynomial in the real and imaginary matrix entries. -/

namespace OpenTanuki.GroupTheory.Coordinates

open Matrix MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The subgroup of invertible matrices preserving the bilinear form with matrix `B`. -/
def formIsometrySubgroup (B : Matrix (Fin n) (Fin n) R) : Subgroup (GL (Fin n) R) where
  carrier := {A | A.valᵀ * B * A.val = B}
  one_mem' := by
    change (1 : Matrix (Fin n) (Fin n) R)ᵀ * B * 1 = B
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  mul_mem' {A D} hA hD := by
    change A.valᵀ * B * A.val = B at hA
    change D.valᵀ * B * D.val = B at hD
    change (A.val * D.val)ᵀ * B * (A.val * D.val) = B
    rw [Matrix.transpose_mul]
    calc
      D.valᵀ * A.valᵀ * B * (A.val * D.val) = D.valᵀ * (A.valᵀ * B * A.val) * D.val := by
        simp only [Matrix.mul_assoc]
      _ = B := by rw [hA, hD]
  inv_mem' {A} hA := by
    change A.valᵀ * B * A.val = B at hA
    change (A⁻¹).valᵀ * B * (A⁻¹).val = B
    have hu : A.val * (A⁻¹).val = 1 := A.mul_inv
    calc
      (A⁻¹).valᵀ * B * (A⁻¹).val = (A⁻¹).valᵀ * (A.valᵀ * B * A.val) * (A⁻¹).val := by rw [hA]
      _ = (A.val * (A⁻¹).val)ᵀ * B * (A.val * (A⁻¹).val) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B := by simp only [hu, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- The determinant-one subgroup preserving the bilinear form with matrix `B`. -/
def specialFormIsometrySubgroup (B : Matrix (Fin n) (Fin n) R) :
    Subgroup (SpecialLinearGroup (Fin n) R) :=
  (formIsometrySubgroup B).comap SpecialLinearGroup.toGL

private noncomputable def formInverseVariables {N : ℕ} (B : Matrix (Fin n) (Fin n) R)
    (label : Fin (n * n) → Fin N) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) R) :=
  (B⁻¹).map C * (matrixVariables R label)ᵀ * B.map C

private theorem eval_formInverseVariables {N : ℕ} (B A : Matrix (Fin n) (Fin n) R)
    (label : Fin (n * n) → Fin N) (x : Fin N → R)
    (hA : (eval x).mapMatrix (matrixVariables R label) = A) :
    (eval x).mapMatrix (formInverseVariables B label) = B⁻¹ * Aᵀ * B := by
  have hC (D : Matrix (Fin n) (Fin n) R) : (eval x).mapMatrix (D.map C) = D := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eval_C]
  rw [formInverseVariables, map_mul, map_mul, hC, hC]
  change B⁻¹ * ((eval x).mapMatrix (matrixVariables R label))ᵀ * B = _
  rw [hA]

/-- The coordinate inverse polynomials for the isometries of an invertible form matrix `B`. -/
noncomputable def formInvPoly (B : Matrix (Fin n) (Fin n) R) :
    Fin (n * n) → MvPolynomial (Fin (n * n)) R :=
  vecOfMatrix (formInverseVariables B id)

/-- Evaluating the inverse polynomials at `A` gives the coordinates of `B⁻¹ Aᵀ B`. -/
theorem eval_formInvPoly_matrix (B A : Matrix (Fin n) (Fin n) R) (i : Fin (n * n)) :
    eval (vecOfMatrix A) (formInvPoly B i) = vecOfMatrix (B⁻¹ * Aᵀ * B) i := by
  change vecOfMatrix ((eval _).mapMatrix (formInverseVariables B id)) i = _
  rw [eval_formInverseVariables B A id _ (eval_matrixVariables_self A)]

/-- The conjugation polynomials for the isometries of an invertible form matrix `B`. -/
noncomputable def formConjPoly (B : Matrix (Fin n) (Fin n) R) :
    Fin (n * n) → MvPolynomial (Fin (n * n + n * n)) R :=
  let left := Fin.castAdd (n * n)
  vecOfMatrix (matrixVariables R left * matrixVariables R (Fin.natAdd (n * n)) *
    formInverseVariables B left)

/-- Evaluating the conjugation polynomials gives the coordinates of `A D (B⁻¹ Aᵀ B)`. -/
theorem eval_formConjPoly_matrix (B A D : Matrix (Fin n) (Fin n) R) (i : Fin (n * n)) :
    eval (Fin.append (vecOfMatrix A) (vecOfMatrix D)) (formConjPoly B i) =
      vecOfMatrix (A * D * (B⁻¹ * Aᵀ * B)) i := by
  change vecOfMatrix ((eval _).mapMatrix ((_ * _) * formInverseVariables B _)) i = _
  rw [map_mul, map_mul, eval_matrixVariables_left, eval_matrixVariables_right,
    eval_formInverseVariables B A _ _ (eval_matrixVariables_left A (vecOfMatrix D))]

private theorem formInverse_eq (B : Matrix (Fin n) (Fin n) R) (hB : IsUnit B.det)
    (A : GL (Fin n) R) (hA : A.valᵀ * B * A.val = B) :
    B⁻¹ * A.valᵀ * B = (A⁻¹).val := by
  rw [Matrix.GeneralLinearGroup.coe_inv]
  symm
  apply Matrix.inv_eq_left_inv
  calc
    B⁻¹ * A.valᵀ * B * A.val = B⁻¹ * (A.valᵀ * B * A.val) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA, Matrix.nonsing_inv_mul B hB]

/-- The matrix product polynomials evaluate to multiplication in the form isometry subgroup. -/
theorem eval_orthogonalMulPoly (B : Matrix (Fin n) (Fin n) R) (A D : formIsometrySubgroup B)
    (i : Fin (n * n)) :
    eval (Fin.append (vecOfMatrix A.val.val) (vecOfMatrix D.val.val)) (glMulPoly n R i) =
      vecOfMatrix (A * D).val.val i :=
  eval_glMulPoly A.val D.val i

/-- The inverse polynomials evaluate to inversion in the form isometry subgroup. -/
theorem eval_orthogonalInvPoly (B : Matrix (Fin n) (Fin n) R) (hB : IsUnit B.det)
    (A : formIsometrySubgroup B) (i : Fin (n * n)) :
    eval (vecOfMatrix A.val.val) (formInvPoly B i) = vecOfMatrix (A⁻¹).val.val i := by
  rw [eval_formInvPoly_matrix, formInverse_eq B hB A.val A.prop]
  rfl

/-- The conjugation polynomials evaluate to conjugation in the form isometry subgroup. -/
theorem eval_orthogonalConjPoly (B : Matrix (Fin n) (Fin n) R) (hB : IsUnit B.det)
    (A D : formIsometrySubgroup B) (i : Fin (n * n)) :
    eval (Fin.append (vecOfMatrix A.val.val) (vecOfMatrix D.val.val)) (formConjPoly B i) =
      vecOfMatrix (A * D * A⁻¹).val.val i := by
  rw [eval_formConjPoly_matrix, formInverse_eq B hB A.val A.prop]
  rfl

/-- The matrix product polynomials evaluate to multiplication in the determinant-one subgroup. -/
theorem eval_specialOrthogonalMulPoly (B : Matrix (Fin n) (Fin n) R)
    (A D : specialFormIsometrySubgroup B) (i : Fin (n * n)) :
    eval (Fin.append (vecOfMatrix A.val.val) (vecOfMatrix D.val.val)) (glMulPoly n R i) =
      vecOfMatrix (A * D).val.val i :=
  eval_slMulPoly A.val D.val i

/-- The inverse polynomials evaluate to inversion in the determinant-one isometry subgroup. -/
theorem eval_specialOrthogonalInvPoly (B : Matrix (Fin n) (Fin n) R) (hB : IsUnit B.det)
    (A : specialFormIsometrySubgroup B) (i : Fin (n * n)) :
    eval (vecOfMatrix A.val.val) (formInvPoly B i) = vecOfMatrix (A⁻¹).val.val i := by
  have h : B⁻¹ * A.val.valᵀ * B = (A.val⁻¹).val :=
    formInverse_eq B hB (SpecialLinearGroup.toGL A.val) A.prop
  rw [eval_formInvPoly_matrix, h]
  rfl

/-- The conjugation polynomials evaluate to conjugation in the determinant-one isometry subgroup. -/
theorem eval_specialOrthogonalConjPoly (B : Matrix (Fin n) (Fin n) R) (hB : IsUnit B.det)
    (A D : specialFormIsometrySubgroup B) (i : Fin (n * n)) :
    eval (Fin.append (vecOfMatrix A.val.val) (vecOfMatrix D.val.val)) (formConjPoly B i) =
      vecOfMatrix (A * D * A⁻¹).val.val i := by
  have h : B⁻¹ * A.val.valᵀ * B = (A.val⁻¹).val :=
    formInverse_eq B hB (SpecialLinearGroup.toGL A.val) A.prop
  rw [eval_formConjPoly_matrix, h]
  rfl

/-- The symplectic form with the left block of indices first, followed by the right block. -/
def symplecticForm (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin (n + n)) (Fin (n + n)) R :=
  Matrix.reindexRingEquiv R finSumFinEquiv (Matrix.J (Fin n) R)

private theorem symplecticForm_inv : (symplecticForm n R)⁻¹ = -symplecticForm n R := by
  apply Matrix.inv_eq_right_inv
  change Matrix.reindexRingEquiv R finSumFinEquiv (Matrix.J (Fin n) R) *
    (-Matrix.reindexRingEquiv R finSumFinEquiv (Matrix.J (Fin n) R)) = 1
  rw [← map_neg, ← map_mul, Matrix.mul_neg, Matrix.J_squared, neg_neg, map_one]

/-- A Mathlib symplectic matrix with its two index blocks reindexed by `Fin (n + n)`. -/
def symplecticMatrix (A : Matrix.symplecticGroup (Fin n) R) : Matrix (Fin (n + n)) (Fin (n + n)) R :=
  Matrix.reindexRingEquiv R finSumFinEquiv A.val

private theorem symplecticMatrix_mul (A D : Matrix.symplecticGroup (Fin n) R) :
    symplecticMatrix (A * D) = symplecticMatrix A * symplecticMatrix D :=
  map_mul (Matrix.reindexRingEquiv R finSumFinEquiv) A.val D.val

private theorem symplecticMatrix_inv (A : Matrix.symplecticGroup (Fin n) R) :
    symplecticMatrix A⁻¹ = (symplecticForm n R)⁻¹ * (symplecticMatrix A)ᵀ * symplecticForm n R := by
  rw [symplecticForm_inv]
  change Matrix.reindexRingEquiv R finSumFinEquiv (-(Matrix.J (Fin n) R) * A.valᵀ * Matrix.J (Fin n) R) = _
  rw [map_mul, map_mul, map_neg]
  rfl

/-- The matrix product polynomials evaluate to multiplication in Mathlib's symplectic group. -/
theorem eval_symplecticMulPoly (A D : Matrix.symplecticGroup (Fin n) R) (i : Fin ((n + n) * (n + n))) :
    eval (Fin.append (vecOfMatrix (symplecticMatrix A)) (vecOfMatrix (symplecticMatrix D)))
      (glMulPoly (n + n) R i) = vecOfMatrix (symplecticMatrix (A * D)) i := by
  rw [eval_glMulPoly_matrix, symplecticMatrix_mul]

/-- The inverse polynomials evaluate to inversion in Mathlib's symplectic group. -/
theorem eval_symplecticInvPoly (A : Matrix.symplecticGroup (Fin n) R) (i : Fin ((n + n) * (n + n))) :
    eval (vecOfMatrix (symplecticMatrix A)) (formInvPoly (symplecticForm n R) i) =
      vecOfMatrix (symplecticMatrix A⁻¹) i := by
  rw [eval_formInvPoly_matrix, symplecticMatrix_inv]

/-- The conjugation polynomials evaluate to conjugation in Mathlib's symplectic group. -/
theorem eval_symplecticConjPoly (A D : Matrix.symplecticGroup (Fin n) R) (i : Fin ((n + n) * (n + n))) :
    eval (Fin.append (vecOfMatrix (symplecticMatrix A)) (vecOfMatrix (symplecticMatrix D)))
      (formConjPoly (symplecticForm n R) i) = vecOfMatrix (symplecticMatrix (A * D * A⁻¹)) i := by
  rw [eval_formConjPoly_matrix, symplecticMatrix_mul, symplecticMatrix_mul, symplecticMatrix_inv]

/-- The matrix product polynomials evaluate to multiplication in Mathlib's unitary group. -/
theorem eval_unitaryMulPoly [StarRing R] (A D : Matrix.unitaryGroup (Fin n) R) (i : Fin (n * n)) :
    eval (Fin.append (vecOfMatrix A.val) (vecOfMatrix D.val)) (glMulPoly n R i) =
      vecOfMatrix (A * D).val i :=
  eval_glMulPoly_matrix A.val D.val i

private abbrev ComplexPair (n : ℕ) (S : Type*) :=
  Matrix (Fin n) (Fin n) S × Matrix (Fin n) (Fin n) S

private def complexPairData (A : Matrix (Fin n) (Fin n) ℂ) : ComplexPair n ℝ :=
  (A.map Complex.re, A.map Complex.im)

private def complexPairCoords {S : Type*} (a : ComplexPair n S) : Fin (n * n + n * n) → S :=
  Fin.append (vecOfMatrix a.1) (vecOfMatrix a.2)

private def complexPairMul {S : Type*} [Ring S] (a b : ComplexPair n S) : ComplexPair n S :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def complexPairAdjoint {S : Type*} [Neg S] (a : ComplexPair n S) : ComplexPair n S :=
  (a.1ᵀ, -a.2ᵀ)

private def complexPairMap {S T : Type*} [Ring S] [Ring T] (f : S →+* T)
    (a : ComplexPair n S) : ComplexPair n T :=
  (f.mapMatrix a.1, f.mapMatrix a.2)

private theorem complexPairCoords_map {S T : Type*} [Ring S] [Ring T] (f : S →+* T)
    (a : ComplexPair n S) (i : Fin (n * n + n * n)) :
    f (complexPairCoords a i) = complexPairCoords (complexPairMap f a) i := by
  induction i using Fin.addCases with
  | left j => simp only [complexPairCoords, Fin.append_left]; rfl
  | right j => simp only [complexPairCoords, Fin.append_right]; rfl

private theorem complexPairMul_map {S T : Type*} [Ring S] [Ring T] (f : S →+* T)
    (a b : ComplexPair n S) :
    complexPairMap f (complexPairMul a b) = complexPairMul (complexPairMap f a) (complexPairMap f b) := by
  apply Prod.ext <;> simp only [complexPairMap, complexPairMul, map_mul, map_sub, map_add]

private theorem complexPairAdjoint_map {S T : Type*} [Ring S] [Ring T] (f : S →+* T)
    (a : ComplexPair n S) :
    complexPairMap f (complexPairAdjoint a) = complexPairAdjoint (complexPairMap f a) := by
  apply Prod.ext
  · rfl
  · simp only [complexPairMap, complexPairAdjoint, map_neg]
    rfl

private theorem complexPairData_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    complexPairData (A * B) = complexPairMul (complexPairData A) (complexPairData B) := by
  apply Prod.ext
  · ext i j
    simp only [complexPairData, complexPairMul, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
      Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
  · ext i j
    simp only [complexPairData, complexPairMul, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
      Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]

private theorem complexPairData_inv (A : Matrix.unitaryGroup (Fin n) ℂ) :
    complexPairData A⁻¹.val = complexPairAdjoint (complexPairData A.val) := by
  rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
  apply Prod.ext
  · ext i j
    rfl
  · ext i j
    rfl

private noncomputable def complexPairVariables {N : ℕ} (label : Fin (n * n + n * n) → Fin N) :
    ComplexPair n (MvPolynomial (Fin N) ℝ) :=
  (matrixVariables ℝ (label ∘ Fin.castAdd (n * n)),
    matrixVariables ℝ (label ∘ Fin.natAdd (n * n)))

private theorem eval_complexPairVariables {N : ℕ} (a : ComplexPair n ℝ)
    (label : Fin (n * n + n * n) → Fin N) (x : Fin N → ℝ)
    (h : ∀ i, x (label i) = complexPairCoords a i) :
    complexPairMap (eval x) (complexPairVariables label) = a := by
  apply Prod.ext
  · change (eval x).mapMatrix (matrixVariables ℝ (label ∘ Fin.castAdd (n * n))) = a.1
    rw [eval_matrixVariables]
    ext i j
    simpa only [Matrix.of_apply, Function.comp_apply, complexPairCoords, Fin.append_left,
      vecOfMatrix, Equiv.symm_apply_apply] using h (Fin.castAdd (n * n) (finProdFinEquiv (i, j)))
  · change (eval x).mapMatrix (matrixVariables ℝ (label ∘ Fin.natAdd (n * n))) = a.2
    rw [eval_matrixVariables]
    ext i j
    simpa only [Matrix.of_apply, Function.comp_apply, complexPairCoords, Fin.append_right,
      vecOfMatrix, Equiv.symm_apply_apply] using h (Fin.natAdd (n * n) (finProdFinEquiv (i, j)))

private theorem eval_complexPairVariables_left (a b : ComplexPair n ℝ) :
    complexPairMap (eval (Fin.append (complexPairCoords a) (complexPairCoords b)))
      (complexPairVariables (Fin.castAdd (n * n + n * n))) = a :=
  eval_complexPairVariables a _ _ (Fin.append_left (complexPairCoords a) (complexPairCoords b))

private theorem eval_complexPairVariables_right (a b : ComplexPair n ℝ) :
    complexPairMap (eval (Fin.append (complexPairCoords a) (complexPairCoords b)))
      (complexPairVariables (Fin.natAdd (n * n + n * n))) = b :=
  eval_complexPairVariables b _ _ (Fin.append_right (complexPairCoords a) (complexPairCoords b))

/-- The coordinates of a complex unitary matrix are its row-major real entries followed by
its row-major imaginary entries. -/
def unitaryRealCoords (A : Matrix.unitaryGroup (Fin n) ℂ) : Fin (n * n + n * n) → ℝ :=
  complexPairCoords (complexPairData A.val)

/-- The real coordinate polynomials for multiplication of complex unitary matrices. -/
noncomputable def unitaryMulRealPoly (n : ℕ) :
    Fin (n * n + n * n) → MvPolynomial (Fin ((n * n + n * n) + (n * n + n * n))) ℝ :=
  complexPairCoords (complexPairMul (complexPairVariables (Fin.castAdd (n * n + n * n)))
    (complexPairVariables (Fin.natAdd (n * n + n * n))))

/-- The real coordinate polynomials for inversion of a complex unitary matrix. -/
noncomputable def unitaryInvRealPoly (n : ℕ) :
    Fin (n * n + n * n) → MvPolynomial (Fin (n * n + n * n)) ℝ :=
  complexPairCoords (complexPairAdjoint (complexPairVariables id))

/-- The real coordinate polynomials for conjugation in the complex unitary group. -/
noncomputable def unitaryConjRealPoly (n : ℕ) :
    Fin (n * n + n * n) → MvPolynomial (Fin ((n * n + n * n) + (n * n + n * n))) ℝ :=
  let a := complexPairVariables (n := n) (Fin.castAdd (n * n + n * n))
  let b := complexPairVariables (n := n) (Fin.natAdd (n * n + n * n))
  complexPairCoords (complexPairMul (complexPairMul a b) (complexPairAdjoint a))

/-- Evaluating the real product polynomials gives the product in the complex unitary group. -/
theorem eval_unitaryMulRealPoly (A B : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin (n * n + n * n)) :
    eval (Fin.append (unitaryRealCoords A) (unitaryRealCoords B)) (unitaryMulRealPoly n i) =
      unitaryRealCoords (A * B) i := by
  unfold unitaryRealCoords unitaryMulRealPoly
  rw [complexPairCoords_map, complexPairMul_map, eval_complexPairVariables_left,
    eval_complexPairVariables_right, Matrix.UnitaryGroup.mul_val, complexPairData_mul]

/-- Evaluating the real inverse polynomials gives the inverse in the complex unitary group. -/
theorem eval_unitaryInvRealPoly (A : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin (n * n + n * n)) :
    eval (unitaryRealCoords A) (unitaryInvRealPoly n i) = unitaryRealCoords A⁻¹ i := by
  unfold unitaryRealCoords unitaryInvRealPoly
  rw [complexPairCoords_map, complexPairAdjoint_map,
    eval_complexPairVariables (complexPairData A.val) id _ (fun _ => rfl), complexPairData_inv]

/-- Evaluating the real conjugation polynomials gives conjugation in the complex unitary group. -/
theorem eval_unitaryConjRealPoly (A B : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin (n * n + n * n)) :
    eval (Fin.append (unitaryRealCoords A) (unitaryRealCoords B)) (unitaryConjRealPoly n i) =
      unitaryRealCoords (A * B * A⁻¹) i := by
  unfold unitaryRealCoords unitaryConjRealPoly
  rw [complexPairCoords_map, complexPairMul_map, complexPairMul_map, complexPairAdjoint_map,
    eval_complexPairVariables_left, eval_complexPairVariables_right,
    Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    complexPairData_mul, complexPairData_mul, complexPairData_inv]

end OpenTanuki.GroupTheory.Coordinates
