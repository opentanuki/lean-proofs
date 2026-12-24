import OpenTanuki.AlgebraicGroups.Classical
import OpenTanuki.GroupTheory.Coordinates.Affine
import Catalogue.Se3LieAlgebra

/-! Affine extensions of matrix groups. For a matrix group `G` of degree `n`, its affine extension
consists of the matrices `[[A, v], [0, 1]]` of degree `n + 1` with `A` a point of `G`; it is the
semidirect product of the translations with `G`. This gives the affine group `Aff(n)`, the
Euclidean groups `E(n)` and `SE(n)`, and the similarity group. The points of the affine group are
the matrices of Mathlib's affine automorphisms of `Sⁿ`, and those of `SE(n)` are the matrices of
the special Euclidean subgroup. The Lie algebra of an affine extension consists of the matrices
with zero last row whose leading block lies in the Lie algebra of `G`. The conformal orthogonal
group `CO(n)` of matrices with `Aᵀ A` scalar is a matrix group, and its Lie algebra consists of
the matrices with `Xᵀ + X` scalar; its affine extension is the similarity group. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix MvPolynomial TrivSqZeroExt GroupTheory.Coordinates

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace MatrixAlgGroup

section AffineMatrix

variable {S : Type*} [CommRing S] {n : ℕ}

/-- The matrix `[[A, v], [0, 1]]` of degree `n + 1`, with the homogeneous coordinate last. -/
def affineMatrix (A : Matrix (Fin n) (Fin n) S) (v : Fin n → S) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) S :=
  Matrix.of fun i j => Fin.lastCases (if j = Fin.last n then 1 else 0)
    (fun i' => Fin.lastCases (v i') (fun j' => A i' j') j) i

@[simp] theorem affineMatrix_castSucc_castSucc (A : Matrix (Fin n) (Fin n) S) (v : Fin n → S)
    (i j : Fin n) : affineMatrix A v i.castSucc j.castSucc = A i j := by
  simp only [affineMatrix, Matrix.of_apply, Fin.lastCases_castSucc]

@[simp] theorem affineMatrix_castSucc_last (A : Matrix (Fin n) (Fin n) S) (v : Fin n → S)
    (i : Fin n) : affineMatrix A v i.castSucc (Fin.last n) = v i := by
  simp only [affineMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]

@[simp] theorem affineMatrix_last_castSucc (A : Matrix (Fin n) (Fin n) S) (v : Fin n → S)
    (j : Fin n) : affineMatrix A v (Fin.last n) j.castSucc = 0 := by
  simp only [affineMatrix, Matrix.of_apply, Fin.lastCases_last, Fin.castSucc_ne_last, ite_false]

@[simp] theorem affineMatrix_last_last (A : Matrix (Fin n) (Fin n) S) (v : Fin n → S) :
    affineMatrix A v (Fin.last n) (Fin.last n) = 1 := by
  simp only [affineMatrix, Matrix.of_apply, Fin.lastCases_last, ite_true]

theorem affineMatrix_mul (A B : Matrix (Fin n) (Fin n) S) (v w : Fin n → S) :
    affineMatrix A v * affineMatrix B w = affineMatrix (A * B) (A *ᵥ w + v) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct]

theorem affineMatrix_one : affineMatrix (1 : Matrix (Fin n) (Fin n) S) 0 = 1 := by
  have hl : ∀ i : Fin n, Fin.last n ≠ i.castSucc := fun i h => Fin.castSucc_ne_last i h.symm
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.one_apply, Fin.castSucc_ne_last, hl]

theorem det_affineMatrix (A : Matrix (Fin n) (Fin n) S) (v : Fin n → S) :
    (affineMatrix A v).det = A.det := by
  rw [det_succ_row _ (Fin.last n), Fin.sum_univ_castSucc]
  simp only [affineMatrix_last_castSucc, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
    affineMatrix_last_last, mul_one, Fin.succAbove_last, Fin.val_last]
  rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  congr 1
  ext i j
  simp only [submatrix_apply, affineMatrix_castSucc_castSucc]

/-- A matrix whose last row is the last unit row is `[[A, v], [0, 1]]` for its leading block `A`
and the first `n` entries `v` of its last column. -/
theorem eq_affineMatrix (M : Matrix (Fin (n + 1)) (Fin (n + 1)) S)
    (h0 : ∀ j : Fin n, M (Fin.last n) j.castSucc = 0) (h1 : M (Fin.last n) (Fin.last n) = 1) :
    M = affineMatrix (M.submatrix Fin.castSucc Fin.castSucc) (fun i => M i.castSucc (Fin.last n)) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [h0, h1]

end AffineMatrix

section AffineGroup

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The variable of the entry `(i, j)` of a matrix of degree `n + 1`. -/
private def entryVar (i j : Fin (n + 1)) : Fin ((n + 1) * (n + 1) + 1) :=
  Fin.castSucc (finProdFinEquiv (i, j))

/-- The coordinates of the leading block and the inverse determinant inside the coordinates of a
matrix of degree `n + 1`. -/
private def blockLabel : Fin (n * n + 1) → Fin ((n + 1) * (n + 1) + 1) :=
  Fin.lastCases (Fin.last _)
    (fun k => entryVar (finProdFinEquiv.symm k).1.castSucc (finProdFinEquiv.symm k).2.castSucc)

/-- The equations of the affine extension: the last row is the last unit row, and the leading
block with the inverse determinant satisfies the equations of `G`. -/
private noncomputable def affineEquations (G : MatrixAlgGroup.{u, v} R n) :
    Fin (n + 1 + G.equationCount) → MvPolynomial (Fin ((n + 1) * (n + 1) + 1)) R :=
  Fin.append (Fin.append (fun j : Fin n => X (entryVar (Fin.last n) j.castSucc))
    ![X (entryVar (Fin.last n) (Fin.last n)) - 1]) (fun i => rename blockLabel (G.equations i))

private theorem coordinates_entryVar {S : Type*} [CommRing S] (g : GL (Fin (n + 1)) S)
    (i j : Fin (n + 1)) : coordinates g (entryVar i j) = g.val i j := by
  rw [entryVar, coordinates_castSucc, vecOfMatrix, Equiv.symm_apply_apply]

private theorem coordinates_comp_blockLabel {S : Type*} [CommRing S] (g : GL (Fin (n + 1)) S)
    (h : GL (Fin n) S) (hb : ∀ i j, g.val i.castSucc j.castSucc = h.val i j)
    (hd : g.val.det = h.val.det) : coordinates g ∘ blockLabel = coordinates h := by
  funext k
  induction k using Fin.lastCases with
  | last =>
    simp only [Function.comp_apply, blockLabel, Fin.lastCases_last, coordinates_last]
    congr 2
    exact Units.ext hd
  | cast k =>
    simp only [Function.comp_apply, blockLabel, Fin.lastCases_castSucc, coordinates_entryVar,
      coordinates_castSucc, vecOfMatrix, hb]

variable (G : MatrixAlgGroup.{u, v} R n)

private theorem satisfies_affineEquations {S : Type*} [CommRing S] [Algebra R S]
    (g : GL (Fin (n + 1)) S) :
    Satisfies (affineEquations G) g ↔ (∀ j : Fin n, g.val (Fin.last n) j.castSucc = 0) ∧
      g.val (Fin.last n) (Fin.last n) = 1 ∧
        ∀ i, aeval (coordinates g ∘ blockLabel) (G.equations i) = 0 := by
  simp only [Satisfies, affineEquations, Fin.forall_fin_add, Fin.append_left, Fin.append_right,
    Fin.forall_fin_one, Matrix.cons_val_zero, map_sub, aeval_X, map_one, coordinates_entryVar,
    sub_eq_zero, aeval_rename, and_assoc]

/-- The subgroup of matrices `[[A, v], [0, 1]]` with `A` in a given subgroup. -/
def affineSubgroup {S : Type*} [CommRing S] (H : Subgroup (GL (Fin n) S)) :
    Subgroup (GL (Fin (n + 1)) S) where
  carrier := {g | ∃ h ∈ H, ∃ v, g.val = affineMatrix h.val v}
  one_mem' := ⟨1, H.one_mem, 0, by rw [Units.val_one, Units.val_one, affineMatrix_one]⟩
  mul_mem' := by
    rintro g g' ⟨h, hh, v, hv⟩ ⟨h', hh', v', hv'⟩
    exact ⟨h * h', H.mul_mem hh hh', _, by rw [Units.val_mul, Units.val_mul, hv, hv',
      affineMatrix_mul]⟩
  inv_mem' := by
    rintro g ⟨h, hh, v, hv⟩
    refine ⟨h⁻¹, H.inv_mem hh, -((h⁻¹).val *ᵥ v), ?_⟩
    have hm : affineMatrix (h⁻¹).val (-((h⁻¹).val *ᵥ v)) * g.val = 1 := by
      rw [hv, affineMatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, add_neg_cancel,
        affineMatrix_one]
    calc (g⁻¹).val = affineMatrix (h⁻¹).val (-((h⁻¹).val *ᵥ v)) * g.val * (g⁻¹).val := by
          rw [hm, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.mul_one]

private theorem affine_iff {S : Type v} [CommRing S] [Algebra R S] (g : GL (Fin (n + 1)) S) :
    Satisfies (affineEquations G) g ↔ g ∈ affineSubgroup (G.points S) := by
  rw [satisfies_affineEquations]
  constructor
  · rintro ⟨h0, h1, hG⟩
    have hM := eq_affineMatrix g.val h0 h1
    have hdet : IsUnit (g.val.submatrix Fin.castSucc Fin.castSucc).det := by
      rw [← det_affineMatrix _ (fun i => g.val i.castSucc (Fin.last n)), ← hM]
      exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
    refine ⟨nonsingInvUnit _ hdet, fun i => ?_, _, hM⟩
    rw [← coordinates_comp_blockLabel g (nonsingInvUnit _ hdet) (fun _ _ => rfl)]
    · exact hG i
    · change g.val.det = (g.val.submatrix Fin.castSucc Fin.castSucc).det
      conv_lhs => rw [hM]
      rw [det_affineMatrix]
  · rintro ⟨h, hh, v, hv⟩
    refine ⟨fun j => by rw [hv, affineMatrix_last_castSucc], by rw [hv, affineMatrix_last_last],
      fun i => ?_⟩
    rw [coordinates_comp_blockLabel g h (fun i j => by rw [hv, affineMatrix_castSucc_castSucc])
      (by rw [hv, det_affineMatrix])]
    exact hh i

/-- The affine extension of a matrix group: the matrices `[[A, v], [0, 1]]` of degree `n + 1`
with `A` a point of `G`, the semidirect product of the translations with `G`. -/
noncomputable def affine : MatrixAlgGroup.{u, v} R (n + 1) :=
  ofSubgroups (affineEquations G) (fun S _ _ => affineSubgroup (G.points S))
    (fun _ _ _ g => affine_iff G g)

variable (S : Type v) [CommRing S] [Algebra R S]

theorem points_affine : G.affine.points S = affineSubgroup (G.points S) := by
  rw [affine, points_ofSubgroups]

/-- The Lie algebra of an affine extension consists of the matrices with zero last row whose
leading block lies in the Lie algebra of `G`. -/
theorem mem_lieAlgebra_affine (X : Matrix (Fin (n + 1)) (Fin (n + 1)) S) :
    X ∈ G.affine.lieAlgebra S ↔ (∀ j, X (Fin.last n) j = 0) ∧
      X.submatrix Fin.castSucc Fin.castSucc ∈ G.lieAlgebra S := by
  have hinr : ∀ x : S, (inr x : DualNumber S) = 0 ↔ x = 0 := fun x =>
    ⟨fun h => inr_injective (h.trans (inr_zero S).symm), fun h => by rw [h, inr_zero]⟩
  have e0 : ∀ j : Fin n, tangentMatrix X (Fin.last n) j.castSucc =
      inr (X (Fin.last n) j.castSucc) := fun j => by
    rw [tangentMatrix_apply, Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm, inl_zero, zero_add]
  have e1 : tangentMatrix X (Fin.last n) (Fin.last n) = 1 + inr (X (Fin.last n) (Fin.last n)) := by
    rw [tangentMatrix_apply, Matrix.one_apply_eq, inl_one]
  have key : X (Fin.last n) (Fin.last n) = 0 →
      coordinates (S := DualNumber S) (tangentUnit X) ∘ blockLabel =
      coordinates (S := DualNumber S) (tangentUnit (X.submatrix Fin.castSucc Fin.castSucc)) :=
      fun h1 => by
    refine coordinates_comp_blockLabel _ _ (fun i j => ?_) ?_
    · rw [tangentUnit_val, tangentUnit_val, tangentMatrix_apply, tangentMatrix_apply,
        submatrix_apply]
      simp only [Matrix.one_apply, Fin.castSucc_inj]
    · rw [tangentUnit_val, tangentUnit_val, det_tangentMatrix, det_tangentMatrix, Matrix.trace,
        Matrix.trace, Fin.sum_univ_castSucc]
      simp only [Matrix.diag_apply, submatrix_apply, h1, add_zero]
  change tangentUnit X ∈ G.affine.points (DualNumber S) ↔ _
  rw [affine, points_ofSubgroups, ← affine_iff, satisfies_affineEquations, mem_lieAlgebra,
    mem_points]
  simp only [Satisfies, tangentUnit_val, e0, e1, hinr, add_eq_left]
  constructor
  · rintro ⟨h0, h1, hG⟩
    refine ⟨fun j => ?_, fun i => by rw [← key h1]; exact hG i⟩
    induction j using Fin.lastCases with
    | last => exact h1
    | cast j => exact h0 j
  · rintro ⟨h, hG⟩
    exact ⟨fun j => h _, h _, fun i => by rw [key (h _)]; exact hG i⟩

end AffineGroup

section AffineEquiv

variable {S : Type*} [CommRing S] {n : ℕ}

private theorem affineLinearMatrix_mul (a b : (Fin n → S) ≃ᵃ[S] (Fin n → S)) :
    affineLinearMatrix (a * b) = affineLinearMatrix a * affineLinearMatrix b :=
  LinearMap.toMatrix'_comp a.linear.toLinearMap b.linear.toLinearMap

private theorem affineLinearMatrix_one :
    affineLinearMatrix (1 : (Fin n → S) ≃ᵃ[S] (Fin n → S)) = 1 :=
  LinearMap.toMatrix'_id

private theorem apply_eq (a : (Fin n → S) ≃ᵃ[S] (Fin n → S)) (x : Fin n → S) :
    a x = affineLinearMatrix a *ᵥ x + a 0 := by
  rw [affineLinearMatrix, LinearMap.toMatrix'_mulVec]
  simpa only [vadd_eq_add, add_zero, LinearEquiv.coe_coe] using a.map_vadd 0 x

private theorem mul_apply_zero (a b : (Fin n → S) ≃ᵃ[S] (Fin n → S)) :
    (a * b) 0 = affineLinearMatrix a *ᵥ b 0 + a 0 :=
  apply_eq a (b 0)

private theorem affineMatrix_mul_affine (a b : (Fin n → S) ≃ᵃ[S] (Fin n → S)) :
    affineMatrix (affineLinearMatrix a) (a 0) * affineMatrix (affineLinearMatrix b) (b 0) =
      affineMatrix (affineLinearMatrix (a * b)) ((a * b) 0) := by
  rw [affineMatrix_mul, affineLinearMatrix_mul, mul_apply_zero]

/-- The matrix `[[A, a 0], [0, 1]]` of an affine automorphism `a` of `Sⁿ` in homogeneous
coordinates, where `A` is the matrix of its linear part. -/
noncomputable def affineToGL : ((Fin n → S) ≃ᵃ[S] (Fin n → S)) →* GL (Fin (n + 1)) S where
  toFun a :=
    { val := affineMatrix (affineLinearMatrix a) (a 0)
      inv := affineMatrix (affineLinearMatrix a⁻¹) (a⁻¹ 0)
      val_inv := by
        rw [affineMatrix_mul_affine, mul_inv_cancel, affineLinearMatrix_one]
        exact affineMatrix_one
      inv_val := by
        rw [affineMatrix_mul_affine, inv_mul_cancel, affineLinearMatrix_one]
        exact affineMatrix_one }
  map_one' := Units.ext (by
    change affineMatrix (affineLinearMatrix 1) 0 = 1
    rw [affineLinearMatrix_one, affineMatrix_one])
  map_mul' a b := Units.ext (affineMatrix_mul_affine a b).symm

@[simp] theorem affineToGL_val (a : (Fin n → S) ≃ᵃ[S] (Fin n → S)) :
    (affineToGL a).val = affineMatrix (affineLinearMatrix a) (a 0) := rfl

theorem affineToGL_injective : Function.Injective (affineToGL (S := S) (n := n)) := by
  intro a b h
  have hv := congrArg Units.val h
  simp only [affineToGL_val] at hv
  have hA : affineLinearMatrix a = affineLinearMatrix b := by
    ext i j
    simpa using congrFun (congrFun hv i.castSucc) j.castSucc
  have h0 : a 0 = b 0 := by
    funext i
    simpa using congrFun (congrFun hv i.castSucc) (Fin.last n)
  ext x : 1
  rw [apply_eq a, apply_eq b, hA, h0]

/-- The affine automorphism `x ↦ h x + v` of `Sⁿ`. -/
private noncomputable def affineOf (h : GL (Fin n) S) (v : Fin n → S) :
    (Fin n → S) ≃ᵃ[S] (Fin n → S) where
  toFun x := h.val *ᵥ x + v
  invFun x := (h⁻¹).val *ᵥ (x - v)
  left_inv x := by
    simp only [add_sub_cancel_right, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mulVec]
  right_inv x := by
    simp only [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec,
      sub_add_cancel]
  linear := Matrix.toLinearEquiv' h.val (Units.invertible h)
  map_vadd' p w := by
    change h.val *ᵥ (w + p) + v = Matrix.toLin' h.val w + (h.val *ᵥ p + v)
    rw [Matrix.toLin'_apply, mulVec_add]
    abel

private theorem affineLinearMatrix_affineOf (h : GL (Fin n) S) (v : Fin n → S) :
    affineLinearMatrix (affineOf h v) = h.val := by
  rw [affineLinearMatrix]
  change LinearMap.toMatrix' (Matrix.toLinearEquiv' h.val (Units.invertible h) :
    Module.End S (Fin n → S)) = _
  rw [Matrix.toLinearEquiv'_apply, LinearMap.toMatrix'_toLin']

private theorem affineOf_zero (h : GL (Fin n) S) (v : Fin n → S) : affineOf h v 0 = v := by
  change h.val *ᵥ 0 + v = v
  rw [mulVec_zero, zero_add]

/-- The linear part of an affine automorphism as an invertible matrix. -/
noncomputable def affineLinearUnit (a : (Fin n → S) ≃ᵃ[S] (Fin n → S)) :
    GL (Fin n) S where
  val := affineLinearMatrix a
  inv := affineLinearMatrix a⁻¹
  val_inv := by rw [← affineLinearMatrix_mul, mul_inv_cancel, affineLinearMatrix_one]
  inv_val := by rw [← affineLinearMatrix_mul, inv_mul_cancel, affineLinearMatrix_one]

/-- A matrix lies in the affine extension of `H` exactly when it is the matrix of an affine
automorphism whose linear part lies in `H`. -/
theorem mem_affineSubgroup_iff (H : Subgroup (GL (Fin n) S)) (g : GL (Fin (n + 1)) S) :
    g ∈ affineSubgroup H ↔
      ∃ a, affineToGL a = g ∧ ∃ h ∈ H, h.val = affineLinearMatrix a := by
  constructor
  · rintro ⟨h, hh, v, hv⟩
    refine ⟨affineOf h v, Units.ext ?_, h, hh, (affineLinearMatrix_affineOf h v).symm⟩
    rw [affineToGL_val, affineLinearMatrix_affineOf, affineOf_zero, hv]
  · rintro ⟨a, rfl, h, hh, hv⟩
    exact ⟨h, hh, a 0, by rw [affineToGL_val, hv]⟩

variable {R : Type u} [CommRing R] (T : Type v) [CommRing T] [Algebra R T]

/-- The points of the affine group `Aff(n)` are the matrices of Mathlib's affine automorphisms of
`Tⁿ`. -/
theorem points_affine_generalLinear :
    (generalLinear.{u, v} R n).affine.points T = (affineToGL (S := T) (n := n)).range := by
  ext g
  rw [points_affine, mem_affineSubgroup_iff, points_generalLinear, MonoidHom.mem_range]
  constructor
  · rintro ⟨a, ha, -⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, ha, affineLinearUnit a, Subgroup.mem_top _, rfl⟩

/-- The points of the special Euclidean group `SE(n)` are the matrices of Mathlib's special
Euclidean subgroup of affine automorphisms of `Tⁿ`. -/
theorem points_affine_specialFormIsometry_one :
    (specialFormIsometry.{u, v} (1 : Matrix (Fin n) (Fin n) R)).affine.points T =
      (specialEuclideanSubgroup n T).map affineToGL := by
  ext g
  rw [points_affine, mem_affineSubgroup_iff, Subgroup.mem_map]
  constructor
  · rintro ⟨a, ha, h, hh, hv⟩
    refine ⟨a, ?_, ha⟩
    change affineLinearMatrix a ∈ Matrix.specialOrthogonalGroup (Fin n) T
    rw [← hv]
    exact (mem_points_specialFormIsometry_one T).mp hh
  · rintro ⟨a, ha, hg⟩
    refine ⟨a, hg, affineLinearUnit a, (mem_points_specialFormIsometry_one T).mpr ha, rfl⟩

/-- The points of the Euclidean group `E(n)` are the matrices of the affine automorphisms of `Tⁿ`
with orthogonal linear part. -/
theorem mem_points_affine_formIsometry_one (g : GL (Fin (n + 1)) T) :
    g ∈ (formIsometry.{u, v} (1 : Matrix (Fin n) (Fin n) R)).affine.points T ↔
      ∃ a, affineToGL a = g ∧ affineLinearMatrix a ∈ Matrix.orthogonalGroup (Fin n) T := by
  rw [points_affine, mem_affineSubgroup_iff]
  constructor
  · rintro ⟨a, ha, h, hh, hv⟩
    exact ⟨a, ha, hv ▸ (mem_points_formIsometry_one T).mp hh⟩
  · rintro ⟨a, ha, hO⟩
    exact ⟨a, ha, affineLinearUnit a, (mem_points_formIsometry_one T).mpr hO, rfl⟩

end AffineEquiv

section Conformal

variable (n : ℕ)

/-- The invertible matrices `A` of degree `n` with `Aᵀ A` a scalar matrix. -/
def conformalSubgroup (S : Type*) [CommRing S] : Subgroup (GL (Fin n) S) where
  carrier := {g | ∃ c : S, g.valᵀ * g.val = c • 1}
  one_mem' := ⟨1, by rw [Units.val_one, Matrix.transpose_one, Matrix.one_mul, one_smul]⟩
  mul_mem' := by
    rintro g h ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.valᵀ, hc,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hd, smul_smul]
  inv_mem' := by
    rintro g ⟨c, hc⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact ⟨0, Matrix.ext fun i _ => i.elim0⟩
    have hdet := congrArg Matrix.det hc
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hdet
    have hgu : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
    have hcu : IsUnit c := (isUnit_pow_iff hn.ne').mp (hdet ▸ hgu.mul hgu)
    obtain ⟨u, rfl⟩ := hcu
    have hleft : ((↑u⁻¹ : S) • g.valᵀ) * g.val = 1 := by
      rw [Matrix.smul_mul, hc, smul_smul, Units.inv_mul, one_smul]
    have hinv : (g⁻¹).val = (↑u⁻¹ : S) • g.valᵀ := by
      calc (g⁻¹).val = ((↑u⁻¹ : S) • g.valᵀ) * g.val * (g⁻¹).val := by
            rw [hleft, Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.mul_one]
    have hggt : g.val * g.valᵀ = (↑u : S) • 1 := by
      have h1 : g.val * ((↑u⁻¹ : S) • g.valᵀ) = 1 := by
        rw [← hinv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [Matrix.mul_smul] at h1
      calc g.val * g.valᵀ = (↑u : S) • ((↑u⁻¹ : S) • (g.val * g.valᵀ)) := by
            rw [smul_smul, Units.mul_inv, one_smul]
        _ = _ := by rw [h1]
    refine ⟨↑u⁻¹, ?_⟩
    rw [hinv, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
      hggt, smul_smul, smul_smul, mul_assoc, Units.inv_mul, mul_one]

variable {R : Type u} [CommRing R]

/-- The Gram matrix `Aᵀ A` of the matrix of entry variables. -/
private noncomputable def gramVariables (R : Type u) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n + 1)) R) :=
  (matrixVariables R (n := n) Fin.castSucc)ᵀ * matrixVariables R Fin.castSucc

/-- The off-diagonal entries `(Aᵀ A)_ij`, `i ≠ j`, of the Gram matrix, with zero on the diagonal. -/
private noncomputable def gramOffDiagonal (R : Type u) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n + 1)) R) :=
  Matrix.of fun i j => if i = j then 0 else gramVariables R n i j

/-- The differences `(Aᵀ A)_ii - (Aᵀ A)_jj` of the diagonal entries of the Gram matrix. -/
private noncomputable def gramDiagonalDifference (R : Type u) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n + 1)) R) :=
  Matrix.of fun i j => gramVariables R n i i - gramVariables R n j j

private theorem conformal_iff {S : Type*} [CommRing S] [Algebra R S] (g : GL (Fin n) S) :
    Satisfies (Fin.append (vecOfMatrix (gramOffDiagonal R n))
      (vecOfMatrix (gramDiagonalDifference R n))) g ↔ g ∈ conformalSubgroup n S := by
  have hM : (aeval (coordinates g) : _ →ₐ[R] S).mapMatrix (gramVariables R n) =
        g.valᵀ * g.val := by
    rw [gramVariables, map_mul,
      AlgHom.mapMatrix_apply (M := (matrixVariables R (n := n) Fin.castSucc)ᵀ),
      Matrix.transpose_map, ← AlgHom.mapMatrix_apply, aeval_matrixVariables_coordinates]
  have he : ∀ i j, aeval (coordinates g) (gramVariables R n i j) = (g.valᵀ * g.val) i j :=
    fun i j => by
      rw [← hM]
      rfl
  rw [satisfies_append, satisfies_vecOfMatrix_iff, satisfies_vecOfMatrix_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hoff : ∀ i j, i ≠ j → (g.valᵀ * g.val) i j = 0 := fun i j hij => by
      have := congrFun (congrFun h1 i) j
      simpa only [gramOffDiagonal, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        hij, ↓reduceIte, he, Matrix.zero_apply] using this
    have hdiag : ∀ i j, (g.valᵀ * g.val) i i = (g.valᵀ * g.val) j j := fun i j => by
      have := congrFun (congrFun h2 i) j
      simp only [gramDiagonalDifference, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        map_sub, he, Matrix.zero_apply] at this
      exact sub_eq_zero.mp this
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact ⟨0, Matrix.ext fun i _ => i.elim0⟩
    refine ⟨(g.valᵀ * g.val) ⟨0, hn⟩ ⟨0, hn⟩, Matrix.ext fun i j => ?_⟩
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hij
    · rw [← hij, mul_one, hdiag]
    · rw [mul_zero, hoff i j hij]
  · rintro ⟨c, hc⟩
    refine ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
    · simp only [gramOffDiagonal, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.zero_apply]
      split_ifs with hij
      · exact map_zero _
      · rw [he, hc, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
    · simp only [gramDiagonalDifference, AlgHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.of_apply, Matrix.zero_apply, map_sub, he, hc, Matrix.smul_apply,
        Matrix.one_apply_eq, sub_self]

/-- The conformal orthogonal group `CO(n)`: the invertible matrices `A` of degree `n` with `Aᵀ A`
scalar, cut out by the equations `(Aᵀ A)_ij = 0` for `i ≠ j` and `(Aᵀ A)_ii = (Aᵀ A)_jj`. -/
noncomputable def conformalOrthogonal : MatrixAlgGroup.{u, v} R n :=
  ofSubgroups (Fin.append (vecOfMatrix (gramOffDiagonal R n))
      (vecOfMatrix (gramDiagonalDifference R n)))
    (fun S _ _ => conformalSubgroup n S) (fun _ _ _ g => conformal_iff n g)

variable (S : Type v) [CommRing S] [Algebra R S]

theorem points_conformalOrthogonal :
    (conformalOrthogonal.{u, v} n (R := R)).points S = conformalSubgroup n S := by
  rw [conformalOrthogonal, points_ofSubgroups]

/-- The Lie algebra of the conformal orthogonal group consists of the matrices `X` with `Xᵀ + X`
scalar. -/
theorem mem_lieAlgebra_conformalOrthogonal (X : Matrix (Fin n) (Fin n) S) :
    X ∈ (conformalOrthogonal.{u, v} n (R := R)).lieAlgebra S ↔ ∃ c : S, Xᵀ + X = c • 1 := by
  change tangentUnit X ∈ (conformalOrthogonal.{u, v} n (R := R)).points (DualNumber S) ↔ _
  rw [points_conformalOrthogonal]
  have h1 : ((1 : Matrix (Fin n) (Fin n) S).map (inl : S → DualNumber S)) = 1 :=
    Matrix.map_one _ (inl_zero S) (inl_one S)
  have hT : (tangentMatrix X)ᵀ * tangentMatrix X = 1 + (Xᵀ + X).map inr := by
    have := tangentMatrix_transpose_mul_mul S X 1
    rw [h1, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] at this
    exact this
  change (∃ c, (tangentMatrix X)ᵀ * tangentMatrix X = c • 1) ↔ _
  rw [hT]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.snd, ?_⟩
    ext i j
    have := congrArg snd (congrFun (congrFun hc i) j)
    simp only [Matrix.add_apply, Matrix.map_apply, snd_add, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply] at this
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs at this ⊢ <;> simp_all
  · rintro ⟨c, hc⟩
    refine ⟨1 + inr c, ?_⟩
    rw [hc]
    ext i j : 1
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> simp

/-- The similarity group `Sim(n) = CO(n) ⋉ Sⁿ`: the affine extension of the conformal orthogonal
group, of degree `n + 1`. -/
noncomputable def similarity : MatrixAlgGroup.{u, v} R (n + 1) :=
  (conformalOrthogonal.{u, v} n (R := R)).affine

/-- The points of the similarity group are the matrices of the affine automorphisms of `Sⁿ` whose
linear part `A` has `Aᵀ A` scalar. -/
theorem mem_points_similarity (g : GL (Fin (n + 1)) S) :
    g ∈ (similarity.{u, v} n (R := R)).points S ↔
      ∃ a, affineToGL a = g ∧ ∃ c : S, (affineLinearMatrix a)ᵀ * affineLinearMatrix a = c • 1 := by
  rw [similarity, points_affine, mem_affineSubgroup_iff, points_conformalOrthogonal]
  constructor
  · rintro ⟨a, ha, h, hh, hv⟩
    exact ⟨a, ha, hv ▸ hh⟩
  · rintro ⟨a, ha, hc⟩
    exact ⟨a, ha, affineLinearUnit a, hc, rfl⟩

/-- The Lie algebra of the similarity group consists of the matrices with zero last row whose
leading block `X` has `Xᵀ + X` scalar. -/
theorem mem_lieAlgebra_similarity (X : Matrix (Fin (n + 1)) (Fin (n + 1)) S) :
    X ∈ (similarity.{u, v} n (R := R)).lieAlgebra S ↔ (∀ j, X (Fin.last n) j = 0) ∧
      ∃ c : S, (X.submatrix Fin.castSucc Fin.castSucc)ᵀ + X.submatrix Fin.castSucc Fin.castSucc =
        c • 1 := by
  rw [similarity, mem_lieAlgebra_affine, mem_lieAlgebra_conformalOrthogonal]

end Conformal

section Se3

open Catalogue

/-- The integer matrices of the basis `J_1, J_2, J_3, P_1, P_2, P_3` of `se(3)`: the rotations
`[[ [e_a]×, 0 ], [0, 0]]` and the translations `E_{a,4}`, in homogeneous coordinates. -/
def se3Matrix : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![0, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0],
    !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]]

theorem se3Matrix_commutator (a b : Fin 6) :
    ∑ c, Se3LieAlgebra.tensor ℤ a b c • se3Matrix c = se3Matrix a * se3Matrix b -
      se3Matrix b * se3Matrix a := by
  revert a b
  decide

variable {R : Type u} [CommRing R]

private theorem se3_mem (h2 : IsLeftRegular (2 : R)) (X : Matrix (Fin 4) (Fin 4) R) :
    X ∈ (specialFormIsometry.{u, u} (1 : Matrix (Fin 3) (Fin 3) R)).affine.lieAlgebra R ↔
      (∀ j, X 3 j = 0) ∧ (X.submatrix Fin.castSucc Fin.castSucc)ᵀ =
        -X.submatrix Fin.castSucc Fin.castSucc := by
  rw [mem_lieAlgebra_affine, lieAlgebra_specialFormIsometry_eq _ R
    (by rw [Matrix.det_one]; exact isUnit_one) h2, lieAlgebra_formIsometry_one,
    LieAlgebra.Orthogonal.mem_so]
  rfl

private theorem se3_hmem (h2 : IsLeftRegular (2 : R)) (c : Fin 6) :
    (se3Matrix c).map (Int.cast : ℤ → R) ∈
      (specialFormIsometry.{u, u} (1 : Matrix (Fin 3) (Fin 3) R)).affine.lieAlgebra R := by
  rw [se3_mem h2]
  constructor
  · intro j
    fin_cases c <;> fin_cases j <;> simp [se3Matrix]
  · ext i j
    fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [se3Matrix]

private theorem se3_hspan (h2 : IsLeftRegular (2 : R)) (X : Matrix (Fin 4) (Fin 4) R)
    (hX : X ∈ (specialFormIsometry.{u, u} (1 : Matrix (Fin 3) (Fin 3) R)).affine.lieAlgebra R) :
    ∃ c : Fin 6 → R, ∑ a, c a • (se3Matrix a).map (Int.cast : ℤ → R) = X := by
  rw [se3_mem h2] at hX
  obtain ⟨h0, hs⟩ := hX
  have hs' : ∀ i j : Fin 3, X j.castSucc i.castSucc = -X i.castSucc j.castSucc := fun i j =>
    congrFun (congrFun hs i) j
  have hd : ∀ i : Fin 3, X i.castSucc i.castSucc = 0 := fun i => by
    have := hs' i i
    apply h2
    change 2 * X i.castSucc i.castSucc = 2 * 0
    rw [mul_zero, two_mul]
    nth_rw 2 [this]
    exact add_neg_cancel _
  refine ⟨![X 2 1, X 0 2, X 1 0, X 0 3, X 1 3, X 2 3], ?_⟩
  have e10 : X 1 0 = -X 0 1 := hs' 0 1
  have e20 : X 2 0 = -X 0 2 := hs' 0 2
  have e21 : X 2 1 = -X 1 2 := hs' 1 2
  have d0 : X 0 0 = 0 := hd 0
  have d1 : X 1 1 = 0 := hd 1
  have d2 : X 2 2 = 0 := hd 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [se3Matrix, Fin.sum_univ_succ, h0, e10, e20, e21, d0, d1, d2]

private theorem se3_tensor_cast (a b c : Fin 6) :
    Se3LieAlgebra.tensor R a b c = (Se3LieAlgebra.tensor ℤ a b c : R) := by
  rw [Se3LieAlgebra.tensor_cast, one_mul]
  rfl

private theorem se3_entries (a b : Fin 6) :
    (se3Matrix a).map (Int.cast : ℤ → R) (![2, 0, 1, 0, 1, 2] b) (![1, 2, 0, 3, 3, 3] b) =
      if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [se3Matrix]

/-- When `2` is not a zero divisor, `se(3)` in the catalogue's basis
`J_1, J_2, J_3, P_1, P_2, P_3` is the Lie algebra of the special Euclidean group `SE(3)`, sending
`J_a` to the rotation `[[ [e_a]×, 0 ], [0, 0]]` and `P_a` to the translation `E_{a,4}`. -/
noncomputable def se3LieEquiv (R : Type u) [CommRing R] (h2 : IsLeftRegular (2 : R)) :
    Se3LieAlgebra R ≃ₗ⁅R⁆
      (specialFormIsometry.{u, u} (1 : Matrix (Fin 3) (Fin 3) R)).affine.lieAlgebra R :=
  lieEquivOfCommutators
    (StructAlg.mul_self_of_tensor (fun i j k => (Se3LieAlgebra.tensor_lie R).2.1 j i k)
      (Se3LieAlgebra.tensor_lie R).1)
    (StructAlg.leibniz_of_tensor (Se3LieAlgebra.tensor_lie R).2.2)
    _ (fun c => (se3Matrix c).map (Int.cast : ℤ → R))
    (commutator_map_intCast _ se3_tensor_cast se3Matrix se3Matrix_commutator)
    (linearIndependent_of_entries _ (fun b => (![2, 0, 1, 0, 1, 2] b, ![1, 2, 0, 3, 3, 3] b))
      se3_entries)
    (se3_hmem h2) (se3_hspan h2)

/-- The isomorphism `se3LieEquiv` sends the `c`-th catalogue basis element to the `c`-th basis
matrix. -/
theorem se3LieEquiv_basis (R : Type u) [CommRing R] (h2 : IsLeftRegular (2 : R)) (c : Fin 6) :
    ((se3LieEquiv R h2 (Se3LieAlgebra.basis R c) :
      (specialFormIsometry.{u, u} (1 : Matrix (Fin 3) (Fin 3) R)).affine.lieAlgebra R) :
        Matrix (Fin 4) (Fin 4) R) = (se3Matrix c).map (Int.cast : ℤ → R) :=
  lieEquivOfCommutators_basis _ _ _ _ _ _ _ _ _

/-- The Lie algebra of `SE(3)` over a commutative ring `R` in which `2` is not a zero divisor is
`se(3)_R`. -/
noncomputable def lieAlgebraEquiv_specialEuclidean_three (R : Type u) [CommRing R]
    (h2 : IsLeftRegular (2 : R)) :
    (specialFormIsometry.{u, u} (1 : Matrix (Fin 3) (Fin 3) R)).affine.lieAlgebra R ≃ₗ⁅R⁆
      Se3LieAlgebra R :=
  (se3LieEquiv R h2).symm

end Se3

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
