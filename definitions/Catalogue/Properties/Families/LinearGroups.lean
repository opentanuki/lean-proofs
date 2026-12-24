import Catalogue.Properties.Support.LieGroups
import OpenTanuki.AlgebraicGroups.Classical
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.Localization.Away.Basic

/-! Lemmas shared by the property proofs of the general, special, and projective linear groups.

* The elementary matrices `I + E_ij` and `I + E_ji` with `i ≠ j` do not commute over a nonzero
  commutative ring (`transvection_mul_transvection_ne`): the entry `(i, i)` of their products is
  `2` in one order and `1` in the other.
* The coordinate ring `R[x_ij, δ]/(δ det(x_ij) - 1)` of `GL_n` over a field embeds into the
  localization of the polynomial ring in the entries at the determinant
  (`injective_glCoordinateToLocalization`), an integral domain, so `GL_n` is connected
  (`isConnectedAlgGroup_generalLinear`). -/

namespace Catalogue.Properties.LinearGroups

open OpenTanuki.AlgebraicGroups Matrix MvPolynomial

universe u

section Transvections

variable {S : Type*} [CommRing S] {n : ℕ}

/-- The elementary matrix `I + E_ij` for `i ≠ j`, of determinant one, as an invertible matrix. -/
noncomputable def transvectionGL {i j : Fin n} (h : i ≠ j) : GL (Fin n) S :=
  ⟨transvection i j 1, transvection i j (-1),
    by rw [transvection_mul_transvection_same i j h, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same i j h, neg_add_cancel, transvection_zero]⟩

@[simp] theorem transvectionGL_val {i j : Fin n} (h : i ≠ j) :
    ((transvectionGL h : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) = transvection i j 1 := rfl

/-- Let `i ≠ j`. Then the entry `(i, i)` of `(I + E_ij)(I + E_ji)` is `2`. -/
theorem transvection_mul_transvection_apply_self {i j : Fin n} (h : i ≠ j) :
    (transvection i j (1 : S) * transvection j i 1 : Matrix (Fin n) (Fin n) S) i i = 2 := by
  simp [transvection, Matrix.add_mul, Matrix.mul_add, h.symm, one_add_one_eq_two]

/-- Let `i ≠ j`. Then the entry `(j, j)` of `(I + E_ij)(I + E_ji)` is `1`. -/
theorem transvection_mul_transvection_apply_other {i j : Fin n} (h : i ≠ j) :
    (transvection i j (1 : S) * transvection j i 1 : Matrix (Fin n) (Fin n) S) j j = 1 := by
  simp [transvection, Matrix.add_mul, Matrix.mul_add, h]

/-- Let `i ≠ j`. Then the entry `(i, j)` of `(I + E_ij)(I + E_ji)` is `1`. -/
theorem transvection_mul_transvection_apply_off {i j : Fin n} (h : i ≠ j) :
    (transvection i j (1 : S) * transvection j i 1 : Matrix (Fin n) (Fin n) S) i j = 1 := by
  simp [transvection, Matrix.add_mul, Matrix.mul_add, h, h.symm]

/-- Let `i ≠ j`. Then the entry `(i, j)` of `(I + E_ji)(I + E_ij)` is `1`. -/
theorem transvection_mul_transvection_apply_rev_off {i j : Fin n} (h : i ≠ j) :
    (transvection j i (1 : S) * transvection i j 1 : Matrix (Fin n) (Fin n) S) i j = 1 := by
  simp [transvection, Matrix.add_mul, Matrix.mul_add, h, h.symm]

/-- Let `S` be a nonzero commutative ring and `i ≠ j`. Then the elementary matrices `I + E_ij`
and `I + E_ji` over `S` do not commute. -/
theorem transvection_mul_transvection_ne [Nontrivial S] {i j : Fin n} (h : i ≠ j) :
    (transvection i j (1 : S) * transvection j i 1 : Matrix (Fin n) (Fin n) S) ≠
      transvection j i 1 * transvection i j 1 := by
  intro heq
  have e := congrFun (congrFun heq i) i
  rw [transvection_mul_transvection_apply_self h, transvection_mul_transvection_apply_other h.symm]
    at e
  rw [← one_add_one_eq_two, add_eq_right] at e
  exact one_ne_zero e

end Transvections

section Connected

variable (n : ℕ) (F : Type u) [Field F]

/-- The determinant of the `n × n` matrix of the variables `X_k`, `k = n i + j`, of the
polynomial ring in `n²` variables. -/
noncomputable def detVariables : MvPolynomial (Fin (n * n)) F :=
  (Matrix.of fun i j : Fin n => (X (finProdFinEquiv (i, j)) : MvPolynomial (Fin (n * n)) F)).det

/-- The determinant of the matrix of variables is not zero. -/
theorem detVariables_ne_zero : detVariables n F ≠ 0 := by
  have h : detVariables n F = rename finProdFinEquiv (Matrix.mvPolynomialX (Fin n) (Fin n) F).det := by
    rw [detVariables, AlgHom.map_det]
    congr 1
    ext i j
    simp [Matrix.mvPolynomialX]
  rw [h]
  intro h0
  apply Matrix.det_mvPolynomialX_ne_zero (Fin n) F
  exact rename_injective _ finProdFinEquiv.injective (h0.trans (map_zero _).symm)

/-- The localization of the polynomial ring in the entries at the determinant. -/
abbrev GLLocalization := Localization.Away (detVariables n F)

instance : IsDomain (GLLocalization n F) :=
  IsLocalization.Away.isDomain (S := GLLocalization n F) (detVariables_ne_zero n F)

/-- The evaluation of the entry coordinates at the variables and of the inverse determinant
coordinate at the inverse of the determinant, in the localization. -/
noncomputable def glCoordinates : Fin (n * n + 1) → GLLocalization n F :=
  Fin.lastCases (IsLocalization.Away.invSelf (detVariables n F))
    (fun k => algebraMap (MvPolynomial (Fin (n * n)) F) (GLLocalization n F) (X k))

theorem aeval_glCoordinates_determinantEquation :
    aeval (glCoordinates n F) (MatrixAlgGroup.determinantEquation F n) = 0 := by
  rw [MatrixAlgGroup.determinantEquation, map_sub, map_mul, map_one, AlgHom.map_det,
    MatrixAlgGroup.aeval_matrixVariables, aeval_X]
  have hl : glCoordinates n F (Fin.last (n * n)) =
      IsLocalization.Away.invSelf (detVariables n F) := by
    simp [glCoordinates]
  have hm : (Matrix.of fun i j : Fin n => glCoordinates n F (Fin.castSucc (finProdFinEquiv (i, j)))) =
      (algebraMap (MvPolynomial (Fin (n * n)) F) (GLLocalization n F)).mapMatrix
        (Matrix.of fun i j : Fin n => (X (finProdFinEquiv (i, j)) : MvPolynomial (Fin (n * n)) F)) := by
    ext i j
    simp [glCoordinates]
  rw [hl, hm, ← RingHom.map_det, ← detVariables, IsLocalization.Away.mul_invSelf, sub_self]

/-- The homomorphism from the coordinate ring of `GL_n` to the localization at the determinant. -/
noncomputable def glCoordinateToLocalization :
    (MatrixAlgGroup.generalLinear.{u, u} F n).coordinateRing →ₐ[F] GLLocalization n F :=
  Ideal.Quotient.liftₐ _ (aeval (glCoordinates n F)) fun p hp => by
    have hle : (MatrixAlgGroup.generalLinear.{u, u} F n).equationsIdeal ≤
        RingHom.ker (aeval (glCoordinates n F) : MvPolynomial (Fin (n * n + 1)) F →ₐ[F] _) := by
      apply Ideal.span_le.mpr
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact aeval_glCoordinates_determinantEquation n F
      · exact i.elim0
    exact hle hp

/-- The evaluation of the polynomial ring in the entries at the entry coordinates of the
coordinate ring of `GL_n`. -/
noncomputable def glEntryEval :
    MvPolynomial (Fin (n * n)) F →ₐ[F] (MatrixAlgGroup.generalLinear.{u, u} F n).coordinateRing :=
  aeval fun k => algGroupCoord (MatrixAlgGroup.generalLinear.{u, u} F n) k.castSucc

theorem glEntryEval_detVariables :
    glEntryEval n F (detVariables n F) =
      (universalMatrix (MatrixAlgGroup.generalLinear.{u, u} F n)).det := by
  rw [detVariables, AlgHom.map_det]
  congr 1
  ext i j
  simp [glEntryEval, universalMatrix]

/-- The determinant of the universal matrix of `GL_n` is a unit of its coordinate ring. -/
theorem isUnit_glEntryEval_detVariables : IsUnit (glEntryEval n F (detVariables n F)) := by
  refine IsUnit.of_mul_eq_one (algGroupCoord (MatrixAlgGroup.generalLinear.{u, u} F n)
    (Fin.last (n * n))) ?_
  rw [glEntryEval_detVariables]
  exact det_universalMatrix_mul_coord_last _

/-- The homomorphism back from the localization to the coordinate ring of `GL_n`. -/
noncomputable def glLocalizationToCoordinate :
    GLLocalization n F →ₐ[F] (MatrixAlgGroup.generalLinear.{u, u} F n).coordinateRing :=
  IsLocalization.Away.liftAlgHom (detVariables n F) (isUnit_glEntryEval_detVariables n F)

theorem glLocalizationToCoordinate_comp :
    (glLocalizationToCoordinate n F).comp (glCoordinateToLocalization n F) = AlgHom.id F _ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k
  have hcomp : ∀ p, glCoordinateToLocalization n F (Ideal.Quotient.mk _ p) =
      aeval (glCoordinates n F) p := fun p => rfl
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply, hcomp, aeval_X]
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [glCoordinates, Fin.lastCases_last, glLocalizationToCoordinate,
      IsLocalization.Away.coe_liftAlgHom]
    have h1 : IsLocalization.Away.lift (S := GLLocalization n F) (detVariables n F)
          (isUnit_glEntryEval_detVariables n F)
          (IsLocalization.Away.invSelf (S := GLLocalization n F) (detVariables n F)) *
        IsLocalization.Away.lift (S := GLLocalization n F) (detVariables n F)
          (isUnit_glEntryEval_detVariables n F)
          (algebraMap _ (GLLocalization n F) (detVariables n F)) = 1 := by
      rw [← map_mul, mul_comm (IsLocalization.Away.invSelf (S := GLLocalization n F) _),
        IsLocalization.Away.mul_invSelf, map_one]
    rw [IsLocalization.Away.lift_eq (S := GLLocalization n F) (detVariables n F)] at h1
    have h2 : (glEntryEval n F (detVariables n F)) *
        algGroupCoord (MatrixAlgGroup.generalLinear.{u, u} F n) (Fin.last (n * n)) = 1 := by
      rw [glEntryEval_detVariables]
      exact det_universalMatrix_mul_coord_last _
    calc _ = IsLocalization.Away.lift (S := GLLocalization n F) (detVariables n F)
          (isUnit_glEntryEval_detVariables n F)
          (IsLocalization.Away.invSelf (S := GLLocalization n F) (detVariables n F)) *
          ((glEntryEval n F (detVariables n F)) *
            algGroupCoord (MatrixAlgGroup.generalLinear.{u, u} F n) (Fin.last (n * n))) := by
          rw [h2, mul_one]
      _ = algGroupCoord (MatrixAlgGroup.generalLinear.{u, u} F n) (Fin.last (n * n)) := by
          rw [← mul_assoc]
          erw [h1]
          rw [one_mul]
  · rw [glCoordinates, Fin.lastCases_castSucc, glLocalizationToCoordinate,
      IsLocalization.Away.coe_liftAlgHom,
      IsLocalization.Away.lift_eq (S := GLLocalization n F) (detVariables n F)]
    simp [glEntryEval, algGroupCoord]

/-- The homomorphism from the coordinate ring of `GL_n` over a field to the localization of the
polynomial ring in the entries at the determinant is injective. -/
theorem injective_glCoordinateToLocalization :
    Function.Injective (glCoordinateToLocalization n F) := fun a b h => by
  have ha := AlgHom.congr_fun (glLocalizationToCoordinate_comp n F) a
  have hb := AlgHom.congr_fun (glLocalizationToCoordinate_comp n F) b
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at ha hb
  rw [← ha, ← hb, h]

/-- Let `F` be a field. Then the general linear group `GL_n` over `F` is connected. -/
theorem isConnectedAlgGroup_generalLinear :
    IsConnectedAlgGroup (MatrixAlgGroup.generalLinear.{u, u} F n) :=
  isConnectedAlgGroup_of_injective _ (glCoordinateToLocalization n F).toRingHom
    (injective_glCoordinateToLocalization n F)

/-! ### The special linear group through the retraction `A ↦ A diag(det A⁻¹, 1, …, 1)` -/

/-- The diagonal matrix `diag(det⁻¹, 1, …, 1)` over the localization at the determinant. -/
noncomputable def slDiagonal : Matrix (Fin n) (Fin n) (GLLocalization n F) :=
  Matrix.diagonal fun i => if (i : ℕ) = 0 then IsLocalization.Away.invSelf (detVariables n F) else 1

/-- The matrix of the variables over the localization at the determinant. -/
noncomputable def glVariableMatrix : Matrix (Fin n) (Fin n) (GLLocalization n F) :=
  Matrix.of fun i j => algebraMap (MvPolynomial (Fin (n * n)) F) (GLLocalization n F)
    (X (finProdFinEquiv (i, j)))

theorem det_glVariableMatrix :
    (glVariableMatrix n F).det =
      algebraMap (MvPolynomial (Fin (n * n)) F) (GLLocalization n F) (detVariables n F) := by
  have hm : glVariableMatrix n F = (algebraMap (MvPolynomial (Fin (n * n)) F)
      (GLLocalization n F)).mapMatrix
        (Matrix.of fun i j : Fin n => (X (finProdFinEquiv (i, j)) : MvPolynomial (Fin (n * n)) F)) := by
    ext i j
    simp [glVariableMatrix]
  rw [hm, ← RingHom.map_det, ← detVariables]

theorem det_slDiagonal (hn : 0 < n) :
    (slDiagonal n F).det = IsLocalization.Away.invSelf (detVariables n F) := by
  rw [slDiagonal, Matrix.det_diagonal]
  rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro i _ hi
    have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [this]
  · simp

/-- The point `A diag(det A⁻¹, 1, …, 1)` of `SL_n` over the localization at the determinant, for
the matrix `A` of the variables. -/
noncomputable def slGenericPoint (hn : 0 < n) :
    (MatrixAlgGroup.specialLinear.{u, u} F n).points (GLLocalization n F) :=
  ⟨Matrix.SpecialLinearGroup.toGL ⟨glVariableMatrix n F * slDiagonal n F, by
    rw [Matrix.det_mul, det_glVariableMatrix, det_slDiagonal n F hn,
      IsLocalization.Away.mul_invSelf]⟩, by
    rw [MatrixAlgGroup.mem_points_specialLinear]
    change (glVariableMatrix n F * slDiagonal n F).det = 1
    rw [Matrix.det_mul, det_glVariableMatrix, det_slDiagonal n F hn,
      IsLocalization.Away.mul_invSelf]⟩

/-- The evaluation of the polynomial ring in the entries at the entry coordinates of the
coordinate ring of `SL_n`. -/
noncomputable def slEntryEval :
    MvPolynomial (Fin (n * n)) F →ₐ[F] (MatrixAlgGroup.specialLinear.{u, u} F n).coordinateRing :=
  aeval fun k => algGroupCoord (MatrixAlgGroup.specialLinear.{u, u} F n) k.castSucc

theorem slEntryEval_detVariables :
    slEntryEval n F (detVariables n F) =
      (universalMatrix (MatrixAlgGroup.specialLinear.{u, u} F n)).det := by
  rw [detVariables, AlgHom.map_det]
  congr 1
  ext i j
  simp [slEntryEval, universalMatrix]

/-- The determinant of the universal matrix of `SL_n` is `1`. -/
theorem det_universalMatrix_specialLinear :
    (universalMatrix (MatrixAlgGroup.specialLinear.{u, u} F n)).det = 1 := by
  have h := (universalPoint (MatrixAlgGroup.specialLinear.{u, u} F n)).property
  rw [MatrixAlgGroup.mem_points_specialLinear] at h
  exact h

/-- The homomorphism from the localization at the determinant to the coordinate ring of `SL_n`
that sends the variables to the entry coordinates. -/
noncomputable def slLocalizationToCoordinate :
    GLLocalization n F →ₐ[F] (MatrixAlgGroup.specialLinear.{u, u} F n).coordinateRing :=
  IsLocalization.Away.liftAlgHom (detVariables n F) (by
    rw [slEntryEval_detVariables, det_universalMatrix_specialLinear]
    exact isUnit_one)

theorem slLocalizationToCoordinate_algebraMap (p : MvPolynomial (Fin (n * n)) F) :
    slLocalizationToCoordinate n F (algebraMap _ (GLLocalization n F) p) = slEntryEval n F p := by
  rw [slLocalizationToCoordinate, IsLocalization.Away.coe_liftAlgHom,
    IsLocalization.Away.lift_eq (S := GLLocalization n F) (detVariables n F)]
  rfl

theorem slLocalizationToCoordinate_invSelf :
    slLocalizationToCoordinate n F (IsLocalization.Away.invSelf (detVariables n F)) = 1 := by
  have h := congrArg (slLocalizationToCoordinate n F)
    (IsLocalization.Away.mul_invSelf (S := GLLocalization n F) (detVariables n F))
  rw [map_mul, map_one, slLocalizationToCoordinate_algebraMap, slEntryEval_detVariables,
    det_universalMatrix_specialLinear, one_mul] at h
  exact h

/-- Let `F` be a field and `n ≥ 1`. Then the special linear group `SL_n` over `F` is connected:
the coordinate ring of `SL_n` embeds into the coordinate ring of `GL_n`, an integral domain,
through the retraction `A ↦ A diag(det A⁻¹, 1, …, 1)` of `GL_n` onto `SL_n`. -/
theorem isConnectedAlgGroup_specialLinear (hn : 0 < n) :
    IsConnectedAlgGroup (MatrixAlgGroup.specialLinear.{u, u} F n) := by
  refine isConnectedAlgGroup_of_retraction _ (slGenericPoint n F hn)
    (slLocalizationToCoordinate n F) ?_
  change (slLocalizationToCoordinate n F).toRingHom.mapMatrix
    (glVariableMatrix n F * slDiagonal n F) = _
  rw [map_mul]
  have hd : (slLocalizationToCoordinate n F).toRingHom.mapMatrix (slDiagonal n F) = 1 := by
    rw [slDiagonal, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    split_ifs
    · exact slLocalizationToCoordinate_invSelf n F
    · exact map_one _
  rw [hd, Matrix.mul_one]
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, glVariableMatrix, Matrix.of_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, slLocalizationToCoordinate_algebraMap]
  simp [slEntryEval, universalMatrix]

end Connected

end Catalogue.Properties.LinearGroups
