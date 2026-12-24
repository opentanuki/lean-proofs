import Catalogue.Properties.Support.LieGroups
import OpenTanuki.AlgebraicGroups.Classical
import OpenTanuki.AlgebraicGroups.Lorentz
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Lemmas shared by the property proofs of the orthogonal, special orthogonal, indefinite
orthogonal, Lorentz, and conformal orthogonal groups.

* Signed permutation matrices, with column `a` equal to `s_a e_{τ(a)}` for a permutation `τ` and
  signs `s_a` with `s_a² = 1`, preserve every diagonal form `diag(e)` that `τ` preserves
  (`signedPerm_form`). The quarter turn `quarterTurn i j`, `e_i ↦ e_j ↦ -e_i`, has determinant
  `1` (`det_quarterTurn`), and the quarter turns in the planes `(i, j)` and `(j, k)` for distinct
  `i, j, k` do not commute over a nonzero ring (`quarterTurn_mul_quarterTurn_ne`). The diagonal
  reflection `diagReflection k` has determinant `-1` (`det_diagReflection`).
* A matrix `A` with `Aᵀ diag(e) A = diag(e)` and `e_k² = 1` is invertible (`formUnit`).
* An isometry group of a nondegenerate form over a field of characteristic other than `2` that
  contains a point of determinant `-1` is not connected (`not_isConnectedAlgGroup_formIsometry`):
  the element `(1 + det)/2` of its coordinate ring is an idempotent, `1` at the identity and `0`
  at the point.
* The reflection `x ↦ x - 2 B(x, v) v` in a vector `v` with `B(v, v) = 1` preserves the form `B`
  and has determinant `-1` (`reflection_form`, `det_reflection`); composed with a diagonal
  reflection it gives the boosts that show the noncompactness of the indefinite orthogonal
  groups (`exists_boost`). -/

namespace Catalogue.Properties.OrthogonalGroups

open OpenTanuki.AlgebraicGroups Matrix

universe u

/-- Let `m ≥ 3`. Then `Fin m` has three distinct elements, namely `0`, `1`, and `2`. -/
theorem exists_three_distinct {m : ℕ} (hm : 3 ≤ m) :
    ∃ i j k : Fin m, (i : ℕ) = 0 ∧ (j : ℕ) = 1 ∧ (k : ℕ) = 2 ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, rfl, rfl, rfl, by simp [Fin.ext_iff],
    by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩

section SignedPerm

variable {S : Type*} [CommRing S] {m : ℕ}

/-- The signed permutation matrix whose column `a` is `s a • e_{τ a}`. -/
def signedPerm (τ : Equiv.Perm (Fin m)) (s : Fin m → S) : Matrix (Fin m) (Fin m) S :=
  Matrix.of fun c a => if c = τ a then s a else 0

theorem signedPerm_eq_submatrix (τ : Equiv.Perm (Fin m)) (s : Fin m → S) :
    signedPerm τ s = (diagonal s).submatrix τ.symm id := by
  ext c a
  simp only [signedPerm, Matrix.of_apply, Matrix.submatrix_apply, id, Matrix.diagonal_apply]
  by_cases h : c = τ a
  · subst h
    simp
  · have h' : τ.symm c ≠ a := fun h'' => h (by rw [← h'']; simp)
    simp [h, h']

theorem det_signedPerm (τ : Equiv.Perm (Fin m)) (s : Fin m → S) :
    (signedPerm τ s).det = (Equiv.Perm.sign τ.symm : ℤ) * ∏ a, s a := by
  rw [signedPerm_eq_submatrix, det_permute, det_diagonal]

theorem signedPerm_mul_apply (τ τ' : Equiv.Perm (Fin m)) (s s' : Fin m → S) (x y : Fin m) :
    (signedPerm τ s * signedPerm τ' s') x y = if x = τ (τ' y) then s (τ' y) * s' y else 0 := by
  simp only [Matrix.mul_apply, signedPerm, Matrix.of_apply, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (τ' y)]
  · simp
  · intro c _ hc
    simp [hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Let `e` be a diagonal form preserved by `τ` and let `s_a² = 1`. Then the signed permutation
matrix of `τ` and `s` preserves `diag(e)`. -/
theorem signedPerm_form (τ : Equiv.Perm (Fin m)) (s e : Fin m → S) (hs : ∀ a, s a * s a = 1)
    (he : ∀ a, e (τ a) = e a) :
    (signedPerm τ s)ᵀ * diagonal e * signedPerm τ s = diagonal e := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, signedPerm, Matrix.of_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (τ a)]
  · by_cases hab : a = b
    · subst hab
      simp only [ite_true, Matrix.diagonal_apply_eq]
      rw [he a]
      linear_combination e a * hs a
    · have : τ a ≠ τ b := fun h => hab (τ.injective h)
      simp [this, hab]
  · intro c _ hc
    simp [hc]
  · simp

/-- The quarter turn in the plane of `e_i` and `e_j`: `e_i ↦ e_j`, `e_j ↦ -e_i`, and the other
basis vectors fixed. -/
def quarterTurn (i j : Fin m) : Matrix (Fin m) (Fin m) S :=
  signedPerm (Equiv.swap i j) fun a => if a = j then -1 else 1

theorem quarterTurn_form (i j : Fin m) (e : Fin m → S) (he : e i = e j) :
    (quarterTurn i j)ᵀ * diagonal e * quarterTurn i j = diagonal e := by
  refine signedPerm_form _ _ _ (fun a => by split_ifs <;> simp) fun a => ?_
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, he]
  · rw [h2, he]
  · rfl

theorem det_quarterTurn {i j : Fin m} (h : i ≠ j) : (quarterTurn (S := S) i j).det = 1 := by
  rw [quarterTurn, det_signedPerm, Equiv.symm_swap, Equiv.Perm.sign_swap h]
  rw [Finset.prod_ite_eq' Finset.univ j (fun _ => (-1 : S))]
  simp

/-- Let `S` be a nonzero commutative ring and let `i`, `j`, `k` be distinct. Then the quarter
turns in the planes `(i, j)` and `(j, k)` do not commute: their two products send `e_i` to `e_j`
and to `e_k`. -/
theorem quarterTurn_mul_quarterTurn_ne [Nontrivial S] {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    (quarterTurn i j * quarterTurn j k : Matrix (Fin m) (Fin m) S) ≠
      quarterTurn j k * quarterTurn i j := by
  intro h
  have e := congrFun (congrFun h j) i
  rw [quarterTurn, quarterTurn, signedPerm_mul_apply, signedPerm_mul_apply] at e
  simp [Equiv.swap_apply_def, hij, hik, hjk] at e

/-- The reflection `e_k ↦ -e_k` fixing the other basis vectors. -/
def diagReflection (k : Fin m) : Matrix (Fin m) (Fin m) S :=
  signedPerm (Equiv.refl _) fun a => if a = k then -1 else 1

theorem diagReflection_form (k : Fin m) (e : Fin m → S) :
    (diagReflection k)ᵀ * diagonal e * diagReflection k = diagonal e :=
  signedPerm_form _ _ _ (fun a => by split_ifs <;> simp) fun _ => rfl

theorem det_diagReflection (k : Fin m) : (diagReflection (S := S) k).det = -1 := by
  rw [diagReflection, det_signedPerm, Finset.prod_ite_eq' Finset.univ k (fun _ => (-1 : S))]
  simp

theorem diagReflection_apply_self (k : Fin m) : (diagReflection (S := S) k) k k = -1 := by
  simp [diagReflection, signedPerm]

end SignedPerm

section FormUnit

variable {S : Type*} [CommRing S] {m : ℕ}

/-- A matrix `A` preserving a diagonal form `diag(e)` with `e_k² = 1`, as an invertible matrix
with inverse `diag(e) Aᵀ diag(e)`. -/
def formUnit (e : Fin m → S) (he : ∀ k, e k * e k = 1) (A : Matrix (Fin m) (Fin m) S)
    (hA : Aᵀ * diagonal e * A = diagonal e) : GL (Fin m) S :=
  have hee : diagonal e * diagonal e = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext he)
  have hl : (diagonal e * Aᵀ * diagonal e) * A = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA, hee]
  ⟨A, diagonal e * Aᵀ * diagonal e, mul_eq_one_comm.mp hl, hl⟩

@[simp] theorem formUnit_val (e : Fin m → S) (he : ∀ k, e k * e k = 1)
    (A : Matrix (Fin m) (Fin m) S) (hA : Aᵀ * diagonal e * A = diagonal e) :
    ((formUnit e he A hA : GL (Fin m) S) : Matrix (Fin m) (Fin m) S) = A := rfl

theorem one_eq_diagonal : (1 : Matrix (Fin m) (Fin m) S) = diagonal fun _ => 1 :=
  diagonal_one.symm

/-- The diagonal entries `e_k = 1` for `k < p` and `e_k = -1` for `k ≥ p` of the indefinite
form `diag(1^p, (-1)^q)`. -/
def indefiniteSigns (p q : ℕ) : Fin (p + q) → S := fun k => if (k : ℕ) < p then 1 else -1

theorem indefiniteSigns_mul_self (p q : ℕ) (k : Fin (p + q)) :
    indefiniteSigns (S := S) p q k * indefiniteSigns p q k = 1 := by
  unfold indefiniteSigns
  split_ifs <;> simp

theorem sumElim_finSumFinEquiv_symm (p q : ℕ) (i : Fin (p + q)) :
    Sum.elim (fun _ => (1 : S)) (fun _ => -1) (finSumFinEquiv.symm i) = indefiniteSigns p q i := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp [indefiniteSigns]
  · simp [indefiniteSigns]

theorem indefiniteForm_eq_diagonal (p q : ℕ) :
    MatrixAlgGroup.indefiniteForm p q S = diagonal (indefiniteSigns p q) := by
  ext i j
  simp only [MatrixAlgGroup.indefiniteForm, reindex_apply, submatrix_apply,
    LieAlgebra.Orthogonal.indefiniteDiagonal, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  split_ifs with h
  · subst h
    exact sumElim_finSumFinEquiv_symm p q i
  · rfl

theorem lorentzForm_eq_diagonal :
    MatrixAlgGroup.lorentzForm S = diagonal ![-1, 1, 1, 1] := rfl

end FormUnit

section Disconnected

variable {F : Type u} [Field F] {m : ℕ}

/-- Let `F` be a field with `2 ≠ 0`, let `B` be an `m × m` matrix over `F` with invertible
determinant, and let the isometry group of the form `B` have a point over `F` of determinant
`-1`. Then this isometry group is not connected. -/
theorem not_isConnectedAlgGroup_formIsometry (h2 : (2 : F) ≠ 0) (B : Matrix (Fin m) (Fin m) F)
    (hB : IsUnit B.det) (g : GL (Fin m) F)
    (hg : g ∈ (MatrixAlgGroup.formIsometry.{u, u} B).points F)
    (hdet : (g : Matrix (Fin m) (Fin m) F).det = -1) :
    ¬ IsConnectedAlgGroup (MatrixAlgGroup.formIsometry.{u, u} B) := by
  set G := MatrixAlgGroup.formIsometry.{u, u} B
  have hM := (MatrixAlgGroup.mem_points_formIsometry B G.coordinateRing).mp (universalPoint G).property
  rw [universalPoint_val] at hM
  set M := universalMatrix G
  have hu : IsUnit (B.map (algebraMap F G.coordinateRing)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hB.map _
  have hd : M.det * M.det = 1 := by
    have := congrArg Matrix.det hM
    rw [det_mul, det_mul, det_transpose] at this
    apply hu.mul_left_cancel
    linear_combination this
  set c : G.coordinateRing := algebraMap F G.coordinateRing (2⁻¹)
  have hc : c * 2 = 1 := by
    have h2' : (2 : G.coordinateRing) = algebraMap F G.coordinateRing 2 := (map_ofNat _ 2).symm
    rw [h2', ← map_mul,
      inv_mul_cancel₀ h2, map_one]
  have he : IsIdempotentElem (c * (1 + M.det)) := by
    unfold IsIdempotentElem
    linear_combination (c * (1 + M.det)) * hc + c ^ 2 * hd
  have heval : ∀ x : G.points F, (G.evalPoint x).toRingHom (c * (1 + M.det)) =
      2⁻¹ * (1 + ((x : GL (Fin m) F) : Matrix (Fin m) (Fin m) F).det) := by
    intro x
    rw [map_mul, map_add, map_one, RingHom.map_det, evalPoint_universalMatrix]
    simp [c]
  refine not_isConnectedAlgGroup_of_isIdempotentElem he (G.evalPoint (S := F) 1).toRingHom
    (G.evalPoint (S := F) ⟨g, hg⟩).toRingHom ?_ ?_
  · rw [heval]
    simp only [OneMemClass.coe_one, Units.val_one, det_one]
    rw [← two_mul, mul_one, inv_mul_cancel₀ h2]
  · rw [heval]
    simp [hdet]

end Disconnected

section Reflection

variable {S : Type*} [CommRing S] {m : ℕ}

/-- The reflection `1 - 2 v (ηv)ᵀ` in a vector `v` for the form `η`. -/
def reflection (η : Matrix (Fin m) (Fin m) S) (v : Fin m → S) : Matrix (Fin m) (Fin m) S :=
  1 - (2 : S) • vecMulVec v (η *ᵥ v)

/-- Let `η` be a symmetric matrix and `v` a vector with `vᵀ η v = 1`. Then the reflection in `v`
preserves the form `η`. -/
theorem reflection_form (η : Matrix (Fin m) (Fin m) S) (hη : ηᵀ = η) (v : Fin m → S)
    (hv : v ⬝ᵥ (η *ᵥ v) = 1) : (reflection η v)ᵀ * η * reflection η v = η := by
  have hvη : v ᵥ* η = η *ᵥ v := by rw [← Matrix.mulVec_transpose, hη]
  have hw : (η *ᵥ v) ⬝ᵥ v = 1 := by rw [dotProduct_comm, hv]
  have h1 : vecMulVec (η *ᵥ v) v * η = vecMulVec (η *ᵥ v) (η *ᵥ v) := by
    rw [Matrix.vecMulVec_mul, hvη]
  have h2 : η * vecMulVec v (η *ᵥ v) = vecMulVec (η *ᵥ v) (η *ᵥ v) := Matrix.mul_vecMulVec _ _ _
  have h3 : vecMulVec (η *ᵥ v) (η *ᵥ v) * vecMulVec v (η *ᵥ v) =
      vecMulVec (η *ᵥ v) (η *ᵥ v) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hw, one_smul]
  rw [reflection, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec, sub_mul,
    Matrix.one_mul, Matrix.smul_mul, h1, sub_mul, mul_sub, Matrix.mul_one, mul_sub,
    Matrix.mul_one, Matrix.mul_smul, h2, Matrix.smul_mul, Matrix.mul_smul, h3]
  module

theorem det_reflection (η : Matrix (Fin m) (Fin m) S) (v : Fin m → S)
    (hv : v ⬝ᵥ (η *ᵥ v) = 1) : (reflection η v).det = -1 := by
  have : reflection η v = 1 + vecMulVec (-(2 : S) • v) (η *ᵥ v) := by
    ext a b
    simp [reflection, vecMulVec_apply]
    ring
  rw [this, vecMulVec_eq (ι := Unit), det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
    dotProduct_comm, hv]
  simp only [smul_eq_mul, mul_one]
  ring

theorem reflection_apply (η : Matrix (Fin m) (Fin m) S) (v : Fin m → S) (a b : Fin m) :
    reflection η v a b = (1 : Matrix (Fin m) (Fin m) S) a b - 2 * (v a * (η *ᵥ v) b) := by
  simp [reflection, vecMulVec_apply]

/-- Let `e` be a diagonal form with `e_i = 1` and `e_j = -1` for indices `i ≠ j`, and let
`c² - s² = 1`. Then the product of the reflection in `c e_i + s e_j` and the reflection
`e_i ↦ -e_i` preserves `diag(e)`, has determinant `1`, and has the entry `2c² - 1` at `(i, i)`. -/
theorem exists_boost (e : Fin m → S) {i j : Fin m} (hij : i ≠ j) (hi : e i = 1) (hj : e j = -1)
    (c s : S) (hcs : c * c - s * s = 1) :
    ∃ A : Matrix (Fin m) (Fin m) S, Aᵀ * diagonal e * A = diagonal e ∧ A.det = 1 ∧
      A i i = 2 * c * c - 1 := by
  set v : Fin m → S := Pi.single i c + Pi.single j s
  have hηv : diagonal e *ᵥ v = Pi.single i c - Pi.single j s := by
    ext k
    simp only [mulVec_diagonal, v, Pi.add_apply, Pi.sub_apply]
    by_cases hk : k = i
    · subst hk; simp [hi, hij]
    · by_cases hk' : k = j
      · subst hk'; simp [hj, hk]
      · simp [hk, hk']
  have hv : v ⬝ᵥ (diagonal e *ᵥ v) = 1 := by
    rw [hηv]
    simp only [v, add_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_eq_same,
      Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
    linear_combination hcs
  refine ⟨reflection (diagonal e) v * diagReflection i, ?_, ?_, ?_⟩
  · rw [transpose_mul]
    calc (diagReflection i)ᵀ * (reflection (diagonal e) v)ᵀ * diagonal e *
          (reflection (diagonal e) v * diagReflection i) =
        (diagReflection i)ᵀ * ((reflection (diagonal e) v)ᵀ * diagonal e *
          reflection (diagonal e) v) * diagReflection i := by simp only [Matrix.mul_assoc]
      _ = diagonal e := by
        rw [reflection_form _ (diagonal_transpose e) v hv, diagReflection_form]
  · rw [det_mul, det_reflection _ _ hv, det_diagReflection]
    ring
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [diagReflection_apply_self, reflection_apply, hηv]
      simp only [v, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
        Matrix.one_apply_eq]
      ring
    · intro k _ hk
      simp [diagReflection, signedPerm, hk]
    · simp

end Reflection

section Membership

variable {R : Type u} [CommRing R] {m : ℕ}

/-- A matrix preserving a diagonal form `diag(e)` with `e_k² = 1` is a point over `R` of the
isometry group of `diag(e)`. -/
theorem formUnit_mem_formIsometry (e : Fin m → R) (he : ∀ k, e k * e k = 1)
    (A : Matrix (Fin m) (Fin m) R) (hA : Aᵀ * diagonal e * A = diagonal e) :
    formUnit e he A hA ∈ (MatrixAlgGroup.formIsometry.{u, u} (diagonal e)).points R := by
  rw [MatrixAlgGroup.mem_points_formIsometry, formUnit_val]
  simpa using hA

/-- A matrix of determinant `1` preserving a diagonal form `diag(e)` with `e_k² = 1` is a point
over `R` of the determinant-one isometry group of `diag(e)`. -/
theorem formUnit_mem_specialFormIsometry (e : Fin m → R) (he : ∀ k, e k * e k = 1)
    (A : Matrix (Fin m) (Fin m) R) (hA : Aᵀ * diagonal e * A = diagonal e) (hdet : A.det = 1) :
    formUnit e he A hA ∈ (MatrixAlgGroup.specialFormIsometry.{u, u} (diagonal e)).points R := by
  rw [MatrixAlgGroup.points_specialFormIsometry]
  exact ⟨formUnit_mem_formIsometry e he A hA,
    (MatrixAlgGroup.mem_points_specialLinear R m R).mpr (by rw [formUnit_val, hdet])⟩

end Membership

section Real

/-- Let `A` be a real `m × m` matrix with `Aᵀ A = 1`. Then every entry of `A` has absolute value
at most `1`. -/
theorem abs_apply_le_one {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (h : Aᵀ * A = 1) (i j : Fin m) :
    |A i j| ≤ 1 := by
  have hjj := congrFun (congrFun h j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
  simp only [Matrix.transpose_apply] at hjj
  have hle : A i j * A i j ≤ ∑ k, A k j * A k j :=
    Finset.single_le_sum (f := fun k => A k j * A k j) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [hjj] at hle
  exact abs_le_one_iff_mul_self_le_one.mpr hle

/-- For every real number `C` there are real numbers `c` and `s` with `c² - s² = 1` and
`2c² - 1 > C`. -/
theorem exists_hyperbolic (C : ℝ) : ∃ c s : ℝ, c * c - s * s = 1 ∧ C < 2 * c * c - 1 := by
  refine ⟨|C| + 1, Real.sqrt ((|C| + 1) * (|C| + 1) - 1), ?_, ?_⟩
  · have h0 : 0 ≤ (|C| + 1) * (|C| + 1) - 1 := by nlinarith [abs_nonneg C]
    rw [Real.mul_self_sqrt h0]
    ring
  · nlinarith [abs_nonneg C, le_abs_self C]

end Real

end Catalogue.Properties.OrthogonalGroups
