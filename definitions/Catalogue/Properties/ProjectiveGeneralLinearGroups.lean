import Catalogue.ProjectiveGeneralLinearGroups
import Catalogue.Properties.GeneralLinearGroupsOverFiniteFields
import Catalogue.Properties.SpecialLinearGroupsOverFiniteFields
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! The properties of the projective general linear groups `PGL_n(q)` that the record O000732
asserts: `PGL_1(q)` is trivial, hence abelian, solvable, and perfect, and not simple; for `n ≥ 2` the
group is not abelian; `PGL_2(q)` is solvable for `q ≤ 3`; for `n ≥ 3` it is not solvable; and for
`n ≥ 2` with `gcd(n, q - 1) = 1` and `(n, q) ≠ (2, 2)` it is perfect. In Lean `PGL_n(K)` is the
quotient of Mathlib's `GL (Fin n) K` by its center, the nonzero scalar matrices. The image of the
perfect group `SL_n(K)` is perfect, and it is all of `PGL_n(K)` when every determinant is an `n`-th
power, which holds when `gcd(n, q - 1) = 1`. -/

namespace Catalogue.ProjectiveGeneralLinearGroups

open Catalogue.Properties Catalogue.Properties.GroupFamilies Catalogue.Properties.GroupFamiliesMatrices
  Catalogue.Properties.GroupFamiliesLinear Matrix

variable (n : ℕ) (K : Type) [Field K]

/-- The projection `GL_n(K) → PGL_n(K)`. -/
abbrev mk : GL (Fin n) K →* ProjectiveGeneralLinearGroups n K := QuotientGroup.mk' _

/-- The group `PGL_1(K)` is trivial, since `GL_1(K)` is abelian and equals its center. -/
instance subsingleton_one : Subsingleton (ProjectiveGeneralLinearGroups 1 K) := by
  refine ⟨fun x y => ?_⟩
  induction x using QuotientGroup.induction_on with
  | H g =>
    induction y using QuotientGroup.induction_on with
    | H h =>
      rw [QuotientGroup.eq, Subgroup.mem_center_iff]
      exact fun z => GroupFamiliesAffine.gl_one_comm _ _

/-- The group `PGL_1(K)` is abelian. -/
theorem isCommutative_one : IsCommutative (ProjectiveGeneralLinearGroups 1 K) :=
  isCommutative_of_comm fun _ _ => Subsingleton.elim _ _

/-- The group `PGL_1(K)` is solvable. -/
theorem isSolvableGroup_one : IsSolvableGroup (ProjectiveGeneralLinearGroups 1 K) :=
  isSolvableGroup_of_comm fun _ _ => Subsingleton.elim _ _

/-- The trivial group `PGL_1(K)` is not simple. -/
theorem not_isSimpleGroup_one : ¬ IsSimpleGroup (ProjectiveGeneralLinearGroups 1 K) :=
  not_isSimpleGroup_of_subsingleton

/-- The trivial group `PGL_1(K)` is perfect. -/
theorem isPerfectGroup_one : IsPerfectGroup (ProjectiveGeneralLinearGroups 1 K) :=
  isPerfectGroup_of_subsingleton

/-- Let `n ≥ 2`. Then the images in `PGL_n(K)` of the transvections `E ≔ 1 + e_{12}` and
`F ≔ 1 + e_{21}` do not commute: otherwise `FE = c EF` for a scalar `c`, and the entries `(1, 2)` and
`(1, 1)` would give `1 = c` and `1 = 2c`. -/
theorem mk_mul_ne (hn : 2 ≤ n) :
    mk n K (transvectionGL (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by simp [Fin.ext_iff]) 1) *
        mk n K (transvectionGL (⟨1, by omega⟩ : Fin n) ⟨0, by omega⟩ (by simp [Fin.ext_iff]) 1) ≠
      mk n K (transvectionGL (⟨1, by omega⟩ : Fin n) ⟨0, by omega⟩ (by simp [Fin.ext_iff]) 1) *
        mk n K (transvectionGL (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by simp [Fin.ext_iff]) 1) := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  intro e
  rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
    GeneralLinearGroup.center_eq_range_scalar] at e
  obtain ⟨c, hc⟩ := e
  have h2 := congrArg Units.val (show transvectionGL i1 i0 h01.symm (1 : K) * transvectionGL i0 i1 h01 1 =
      transvectionGL i0 i1 h01 1 * transvectionGL i1 i0 h01.symm 1 *
        GeneralLinearGroup.scalar (Fin n) c by rw [hc, mul_inv_cancel_left])
  have key : (transvection i1 i0 (1 : K)) * transvection i0 i1 1 =
      transvection i0 i1 1 * transvection i1 i0 1 * Matrix.scalar (Fin n) (c : K) := by
    simpa only [Units.val_mul, transvectionGL_val, GeneralLinearGroup.coe_scalar] using h2
  have e01 := congrFun (congrFun key i0) i1
  have e00 := congrFun (congrFun key i0) i0
  simp only [transvection, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply, Matrix.scalar_apply, Matrix.diagonal_apply] at e01 e00
  simp [Finset.sum_add_distrib, add_mul, mul_add, Finset.sum_ite_eq, Finset.sum_ite_eq', h01,
    h01.symm] at e01 e00
  rw [← e01] at e00
  exact one_ne_zero (by linear_combination -e00 : (1 : K) = 0)

/-- Let `n ≥ 2`. Then `PGL_n(K)` is not abelian. -/
theorem not_isCommutative (hn : 2 ≤ n) : ¬ IsCommutative (ProjectiveGeneralLinearGroups n K) :=
  not_isCommutative_of_mul_ne (mk_mul_ne n K hn)

/-- Let `K` be a finite field with at most three elements. Then `PGL_2(K)` is solvable, as a quotient
of the solvable group `GL_2(K)`. -/
theorem isSolvableGroup_two [Fintype K] (hK : Fintype.card K ≤ 3) :
    IsSolvableGroup (ProjectiveGeneralLinearGroups 2 K) :=
  IsSolvableGroup.of_surjective (mk 2 K) (QuotientGroup.mk'_surjective _)
    (GeneralLinearGroupsOverFiniteFields.isSolvableGroup_two K hK)

/-- The image of `SL_n(K)` in `PGL_n(K)`. -/
abbrev slImage : Subgroup (ProjectiveGeneralLinearGroups n K) :=
  ((mk n K).comp SpecialLinearGroup.toGL).range

/-- Let `n ≥ 3`. Then `PGL_n(K)` is not solvable: the image of the perfect group `SL_n(K)` is perfect
and nontrivial. -/
theorem not_isSolvableGroup (hn : 3 ≤ n) : ¬ IsSolvableGroup (ProjectiveGeneralLinearGroups n K) := by
  intro hs
  have hperf : Group.IsPerfect (slImage n K) := by
    have : Group.IsPerfect (SpecialLinearGroup (Fin n) K) := isPerfectGroup_SL hn
    exact Group.IsPerfect.ofSurjective (f := ((mk n K).comp SpecialLinearGroup.toGL).rangeRestrict)
      (MonoidHom.rangeRestrict_surjective _)
  have : Nontrivial (slImage n K) := by
    refine ⟨⟨⟨_, SpecialLinearGroup.transvection (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, by omega⟩)
      (by simp [Fin.ext_iff]) (1 : K), rfl⟩, 1, fun h => ?_⟩⟩
    have hT : SpecialLinearGroup.toGL (SpecialLinearGroup.transvection (i := (⟨0, by omega⟩ : Fin n))
        (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) (1 : K)) =
        transvectionGL (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by simp [Fin.ext_iff]) 1 := Units.ext rfl
    have h1 : mk n K (transvectionGL (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by simp [Fin.ext_iff]) 1) = 1 := by
      rw [← hT]; exact congrArg Subtype.val h
    apply mk_mul_ne n K (by omega)
    rw [h1, one_mul, mul_one]
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup hperf
    (IsSolvableGroup.of_injective (slImage n K).subtype Subtype.val_injective hs)

/-- Let `K` be a finite field, `n ≥ 2`, `gcd(n, |K| - 1) = 1`, and `(n, |K|) ≠ (2, 2)`. Then `PGL_n(K)`
is perfect: every determinant is an `n`-th power `λ^n`, so every class contains the matrix
`λ^{-1} g` of determinant `1`, and `SL_n(K)` is perfect. -/
theorem isPerfectGroup [Fintype K] [DecidableEq K] (hn : 2 ≤ n)
    (hgcd : Nat.Coprime (Fintype.card K - 1) n) (hnq : ¬ (n = 2 ∧ Fintype.card K = 2)) :
    IsPerfectGroup (ProjectiveGeneralLinearGroups n K) := by
  have hsurj : Function.Surjective ((mk n K).comp SpecialLinearGroup.toGL) := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      have hc : (Nat.card Kˣ).Coprime n := by
        rw [Nat.card_eq_fintype_card, Fintype.card_units]; exact hgcd
      obtain ⟨l, hl⟩ := (powCoprime hc).surjective (GeneralLinearGroup.det g)
      rw [powCoprime_apply] at hl
      let s := g * GeneralLinearGroup.scalar (Fin n) l⁻¹
      have hdet : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) l⁻¹) = l⁻¹ ^ n :=
        Units.ext (by
          rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
            det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Units.val_pow_eq_pow_val])
      have hs : GeneralLinearGroup.det s = 1 := by
        simp only [s, map_mul, ← hl, hdet]
        rw [← mul_pow, mul_inv_cancel, one_pow]
      obtain ⟨t, ht⟩ := (SpecialLinearGroup.range_toGL_eq_ker_det (n := Fin n) (R := K)).ge hs
      refine ⟨t, ?_⟩
      show mk n K (SpecialLinearGroup.toGL t) = mk n K g
      rw [ht, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
      rw [GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨l, by simp [s]⟩
  have : Group.IsPerfect (SpecialLinearGroup (Fin n) K) := by
    rcases Nat.lt_or_ge n 3 with h | h
    · obtain rfl : n = 2 := by omega
      have hK : 4 ≤ Fintype.card K := by
        have h2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
        have h3 : Fintype.card K ≠ 3 := fun h3 => by rw [h3] at hgcd; norm_num at hgcd
        have h2' : Fintype.card K ≠ 2 := fun h2' => hnq ⟨rfl, h2'⟩
        omega
      obtain ⟨a, ha, hasq⟩ := SpecialLinearGroupsOverFiniteFields.exists_sq_ne_one K hK
      exact ⟨SL2.commutator_eq_top ha hasq⟩
    · exact isPerfectGroup_SL h
  exact Group.IsPerfect.ofSurjective (f := (mk n K).comp SpecialLinearGroup.toGL) hsurj

end Catalogue.ProjectiveGeneralLinearGroups
