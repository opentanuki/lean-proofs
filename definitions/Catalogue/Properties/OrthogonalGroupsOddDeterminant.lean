import Catalogue.Properties.PlusTypeOrthogonalGroupsOverFiniteFields
import Catalogue.Properties.MinusTypeOrthogonalGroupsOverFiniteFields
import Catalogue.Properties.MinusTypeOrthogonalPlane
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! The orthogonal groups `O^±_{2n}(K)` over a field with `2 ≠ 0` are neither perfect nor simple, and
`O^-_2(K)` is neither perfect nor simple over every field.

If `2 ≠ 0`, the determinant maps the group onto `{±1}`: the exchange of `x_1` and `y_1` (plus type)
and the conjugation of the anisotropic plane (minus type) have determinant `-1`. Its kernel is a
proper normal subgroup containing `-1 ≠ 1`, since the dimension is even. For `O^-_2(K)` the
rotations form a subgroup of index two, which also covers fields of characteristic `2`. -/

namespace Catalogue.Properties.OrthogonalGroupsOddDeterminant

open Catalogue.Properties Catalogue.Properties.GroupFamilies Matrix

section General

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The determinant of the isometry group. -/
noncomputable def detHom (Q : (ι → K) → K) : ↥(FiniteClassicalGroups.isometryGroup Q) →* Kˣ :=
  Matrix.GeneralLinearGroup.det.comp (Subgroup.subtype _)

/-- The isometry `-1`, for a function with `Q(-v) = Q(v)`. -/
theorem neg_one_mem (Q : (ι → K) → K) (hQ : ∀ v, Q (-v) = Q v) :
    (-1 : GL ι K) ∈ FiniteClassicalGroups.isometryGroup Q := fun v => by
  simp [Units.val_neg, Matrix.neg_mulVec, hQ]

/-- Let `2 ≠ 0` and let some isometry have determinant `-1`. Then the isometry group is not
perfect. -/
theorem not_isPerfectGroup_of_det (Q : (ι → K) → K) (h2 : (2 : K) ≠ 0)
    {g : ↥(FiniteClassicalGroups.isometryGroup Q)} (hg : detHom Q g = -1) :
    ¬ IsPerfectGroup ↥(FiniteClassicalGroups.isometryGroup Q) := by
  refine not_isPerfectGroup_of_hom (detHom Q) mul_comm (g := g) ?_
  rw [hg]
  intro h
  apply h2
  have := congrArg Units.val h
  simp only [Units.val_neg, Units.val_one] at this
  linear_combination -this

/-- Let `2 ≠ 0`, let the number of coordinates be even and positive, let `Q(-v) = Q(v)`, and let some
isometry have determinant `-1`. Then the isometry group is not simple: the kernel of the determinant
is proper and contains `-1 ≠ 1`. -/
theorem not_isSimpleGroup_of_det (Q : (ι → K) → K) (hQ : ∀ v, Q (-v) = Q v) (h2 : (2 : K) ≠ 0)
    (heven : Even (Fintype.card ι)) (hpos : 0 < Fintype.card ι)
    {g : ↥(FiniteClassicalGroups.isometryGroup Q)} (hg : detHom Q g = -1) :
    ¬ IsSimpleGroup ↥(FiniteClassicalGroups.isometryGroup Q) := by
  have hne : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
  refine not_isSimpleGroup_of_hom (detHom Q) (g := ⟨-1, neg_one_mem Q hQ⟩) (g' := g) ?_ ?_ ?_
  · intro h
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp hpos
    have := congrFun (congrFun (congrArg (fun x : ↥(FiniteClassicalGroups.isometryGroup Q) =>
      (x.val.val : Matrix ι ι K)) h) i) i
    simp only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq,
      OneMemClass.coe_one] at this
    exact hne this
  · apply Units.ext
    simp only [detHom, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Matrix.GeneralLinearGroup.val_det_apply, Units.val_neg, Units.val_one, Matrix.det_neg,
      Matrix.det_one, mul_one]
    exact heven.neg_one_pow
  · rw [hg]
    intro h
    exact hne (congrArg Units.val h)

end General

/-! ### Plus type -/

section Plus

variable (n : ℕ) (K : Type) [Field K]

/-- The exchange of the coordinates `x_1` and `y_1`. -/
noncomputable def swapX (hn : 1 ≤ n) : GL (Fin n ⊕ Fin n) K :=
  let σ : Equiv.Perm (Fin n ⊕ Fin n) := Equiv.swap (Sum.inl ⟨0, hn⟩) (Sum.inr ⟨0, hn⟩)
  ⟨σ.permMatrix K, σ.permMatrix K, by rw [← permMatrix_mul, Equiv.swap_mul_self, permMatrix_one],
    by rw [← permMatrix_mul, Equiv.swap_mul_self, permMatrix_one]⟩

theorem swapX_mem (hn : 1 ≤ n) :
    swapX n K hn ∈ FiniteClassicalGroups.isometryGroup (PlusTypeOrthogonalGroups.form n K) := by
  intro v
  show PlusTypeOrthogonalGroups.form n K ((Equiv.swap (Sum.inl ⟨0, hn⟩) (Sum.inr ⟨0, hn⟩)).permMatrix K *ᵥ v) = _
  rw [Matrix.permMatrix_mulVec]
  simp only [PlusTypeOrthogonalGroups.form, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = ⟨0, hn⟩
  · subst hi; simp [Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hi]) (by simp),
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hi])]

theorem det_swapX (hn : 1 ≤ n) :
    detHom (PlusTypeOrthogonalGroups.form n K) ⟨swapX n K hn, swapX_mem n K hn⟩ = -1 := by
  apply Units.ext
  simp only [detHom, MonoidHom.comp_apply, Subgroup.coe_subtype,
    Matrix.GeneralLinearGroup.val_det_apply, swapX, Matrix.det_permutation,
    Equiv.Perm.sign_swap (show (Sum.inl ⟨0, hn⟩ : Fin n ⊕ Fin n) ≠ Sum.inr ⟨0, hn⟩ by simp)]
  simp

theorem plus_form_neg (v : Fin n ⊕ Fin n → K) :
    PlusTypeOrthogonalGroups.form n K (-v) = PlusTypeOrthogonalGroups.form n K v := by
  simp [PlusTypeOrthogonalGroups.form]

/-- Let `n ≥ 1` and `2 ≠ 0` in `K`. Then `O^+_{2n}(K)` is not perfect. -/
theorem plus_not_isPerfectGroup (hn : 1 ≤ n) (h2 : (2 : K) ≠ 0) :
    ¬ IsPerfectGroup (PlusTypeOrthogonalGroupsOverFiniteFields n K) :=
  not_isPerfectGroup_of_det _ h2 (det_swapX n K hn)

/-- Let `n ≥ 1` and `2 ≠ 0` in `K`. Then `O^+_{2n}(K)` is not simple. -/
theorem plus_not_isSimpleGroup (hn : 1 ≤ n) (h2 : (2 : K) ≠ 0) :
    ¬ IsSimpleGroup (PlusTypeOrthogonalGroupsOverFiniteFields n K) :=
  not_isSimpleGroup_of_det _ (plus_form_neg n K) h2 ⟨n, by simp⟩ (by simp; omega)
    (det_swapX n K hn)

end Plus

/-! ### Minus type -/

section Minus

variable (n : ℕ) (K : Type) [Field K] (a : K)

theorem det_sigma :
    detHom (MinusTypeOrthogonalGroups.form n K a)
      (MinusTypeOrthogonalGroupsOverFiniteFields.sigma n K a) = -1 := by
  apply Units.ext
  simp only [detHom, MonoidHom.comp_apply, Subgroup.coe_subtype,
    Matrix.GeneralLinearGroup.val_det_apply, MinusTypeOrthogonalGroupsOverFiniteFields.sigma,
    MinusTypeOrthogonalGroupsOverFiniteFields.onPlane, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    one_mul, MinusTypeOrthogonalGroupsOverFiniteFields.sigmaMat, Matrix.det_fin_two_of]
  simp

theorem minus_form_neg (v : (Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin 2 → K) :
    MinusTypeOrthogonalGroups.form n K a (-v) = MinusTypeOrthogonalGroups.form n K a v := by
  simp [MinusTypeOrthogonalGroups.form]

/-- Let `2 ≠ 0` in `K`. Then `O^-_{2n}(K)` is not perfect. -/
theorem minus_not_isPerfectGroup (h2 : (2 : K) ≠ 0) :
    ¬ IsPerfectGroup (MinusTypeOrthogonalGroupsOverFiniteFields n K a) :=
  not_isPerfectGroup_of_det _ h2 (det_sigma n K a)

/-- Let `2 ≠ 0` in `K`. Then `O^-_{2n}(K)` is not simple. -/
theorem minus_not_isSimpleGroup (h2 : (2 : K) ≠ 0) :
    ¬ IsSimpleGroup (MinusTypeOrthogonalGroupsOverFiniteFields n K a) :=
  not_isSimpleGroup_of_det _ (minus_form_neg n K a) h2 ⟨n - 1 + 1, by simp; ring⟩ (by simp)
    (det_sigma n K a)

end Minus

/-! ### `O^-_2(K)` over every field -/

section Plane

open MinusTypeOrthogonalPlane

variable {K : Type} [Field K] {a : K}

/-- The parity `O^-_2(K) → {±1}`: `1` on rotations and `-1` on reflections. -/
noncomputable def parity (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) : G2 K a →* ℤˣ where
  toFun g := by classical exact if IsRot g then 1 else -1
  map_one' := by simp [isRot_one]
  map_mul' g h := by
    classical
    have := isRot_mul ha g h
    by_cases hg : IsRot g <;> by_cases hh : IsRot h <;> simp_all

theorem sigma_not_isRot : ¬ IsRot (MinusTypeOrthogonalGroupsOverFiniteFields.sigma 1 K a) := by
  rintro ⟨h1, -⟩
  simp [ent, MinusTypeOrthogonalGroupsOverFiniteFields.sigma,
    MinusTypeOrthogonalGroupsOverFiniteFields.onPlane,
    MinusTypeOrthogonalGroupsOverFiniteFields.sigmaMat] at h1

theorem mu_isRot (ha0 : a ≠ 0) : IsRot (MinusTypeOrthogonalGroupsOverFiniteFields.mu 1 K a ha0) := by
  refine ⟨?_, ?_⟩
  · simp [ent, MinusTypeOrthogonalGroupsOverFiniteFields.mu,
      MinusTypeOrthogonalGroupsOverFiniteFields.onPlane,
      MinusTypeOrthogonalGroupsOverFiniteFields.muMat, ha0]
  · simp only [ent, MinusTypeOrthogonalGroupsOverFiniteFields.mu,
      MinusTypeOrthogonalGroupsOverFiniteFields.onPlane,
      MinusTypeOrthogonalGroupsOverFiniteFields.muMat]
    simp
    ring

theorem mu_ne_one (ha0 : a ≠ 0) : MinusTypeOrthogonalGroupsOverFiniteFields.mu 1 K a ha0 ≠ 1 := by
  intro h
  have := congrArg (fun g : G2 K a => ent g 0 1) h
  simp [ent, MinusTypeOrthogonalGroupsOverFiniteFields.mu,
    MinusTypeOrthogonalGroupsOverFiniteFields.onPlane,
    MinusTypeOrthogonalGroupsOverFiniteFields.muMat] at this

/-- Let `X^2 + X + a` have no root in `K`. Then `O^-_2(K)` is not perfect: the parity of rotations
and reflections is a homomorphism onto `{±1}`. -/
theorem minus_two_not_isPerfectGroup (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) :
    ¬ IsPerfectGroup (MinusTypeOrthogonalGroupsOverFiniteFields 1 K a) := by
  classical
  refine not_isPerfectGroup_of_hom (parity ha) mul_comm
    (g := MinusTypeOrthogonalGroupsOverFiniteFields.sigma 1 K a) ?_
  simp [parity, sigma_not_isRot]

/-- Let `X^2 + X + a` have no root in `K`. Then `O^-_2(K)` is not simple: the rotations form a proper
normal subgroup, which contains the multiplication by an element of norm one other than `1`. -/
theorem minus_two_not_isSimpleGroup (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) :
    ¬ IsSimpleGroup (MinusTypeOrthogonalGroupsOverFiniteFields 1 K a) := by
  classical
  have ha0 := MinusTypeOrthogonalGroupsOverFiniteFields.ne_zero_of_noRoot K a ha
  refine not_isSimpleGroup_of_hom (parity ha) (g := MinusTypeOrthogonalGroupsOverFiniteFields.mu 1 K a ha0)
    (g' := MinusTypeOrthogonalGroupsOverFiniteFields.sigma 1 K a) (mu_ne_one ha0) ?_ ?_
  · simp [parity, mu_isRot ha0]
  · simp [parity, sigma_not_isRot]

end Plane

end Catalogue.Properties.OrthogonalGroupsOddDeterminant
