import Catalogue.PlusTypeOrthogonalGroupsOverFiniteFields
import Catalogue.Properties.GeneralLinearGroupsOverFiniteFields
import Catalogue.Properties.Support.GroupFamiliesClassical

/-! The properties of the plus-type orthogonal groups `O^+_{2n}(q)` that the record O000735 asserts
and that are proved here: for `n ≥ 2` the group is not abelian, and for `n ≥ 3` it is not solvable.
In Lean `O^+_{2n}(K)` is the isometry group of the form `x_1 y_1 + ⋯ + x_n y_n` on `K^n ⊕ K^n`. The
block matrices `[[A, 0], [0, (A^{-1})ᵀ]]` for `A ∈ GL_n(K)` are isometries, since
`(Ax) · ((A^{-1})ᵀ y) = x · y`, so `GL_n(K)` embeds into `O^+_{2n}(K)` (`emb`).

For `n = 1` the group `O^+_2(K)` is solvable: an isometry `[[p, q], [r, s]]` of `x_1 y_1` satisfies
`pr = qs = 0` and `ps + qr = 1`, so it is diagonal or antidiagonal; products and inverses respect this
parity, so every commutator is diagonal, and diagonal matrices commute. -/

namespace Catalogue.PlusTypeOrthogonalGroupsOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies Matrix

variable (n : ℕ) (K : Type) [Field K]

open GroupFamiliesClassical

/-- The block matrix `[[A, 0], [0, (A^{-1})ᵀ]]` preserves the form `x · y`. -/
theorem blockHom_mem (g : GL (Fin n) K) :
    blockHom g ∈ FiniteClassicalGroups.isometryGroup (PlusTypeOrthogonalGroups.form n K) :=
  fun v => dotProduct_blockMatrix g v

/-- The embedding `A ↦ [[A, 0], [0, (A^{-1})ᵀ]]` of `GL_n(K)` into `O^+_{2n}(K)`. -/
def emb : GL (Fin n) K →* PlusTypeOrthogonalGroupsOverFiniteFields n K :=
  (blockHom (n := n) (K := K)).codRestrict _ (blockHom_mem n K)

/-- The embedding of `GL_n(K)` into `O^+_{2n}(K)` is injective. -/
theorem emb_injective : Function.Injective (emb n K) := fun _ _ e =>
  blockHom_injective (congrArg Subtype.val e)

/-- Let `n ≥ 2`. Then `O^+_{2n}(K)` is not abelian, since it contains `GL_n(K)`. -/
theorem not_isCommutative (hn : 2 ≤ n) :
    ¬ IsCommutative (PlusTypeOrthogonalGroupsOverFiniteFields n K) := fun h =>
  GeneralLinearGroupsOverFiniteFields.not_isCommutative n K hn (isCommutative_of_comm fun a b =>
    emb_injective n K (by rw [map_mul, map_mul, IsCommutative.comm h]))

/-- Let `n ≥ 3`. Then `O^+_{2n}(K)` is not solvable, since it contains `GL_n(K)`. -/
theorem not_isSolvableGroup (hn : 3 ≤ n) :
    ¬ IsSolvableGroup (PlusTypeOrthogonalGroupsOverFiniteFields n K) := fun h =>
  GeneralLinearGroupsOverFiniteFields.not_isSolvableGroup n K hn
    (IsSolvableGroup.of_injective (emb n K) (emb_injective n K) h)

/-! ### The group `O^+_2(K)` -/

section Two

/-- The coordinate `x_1`. -/
abbrev X1 : Fin 1 ⊕ Fin 1 := Sum.inl 0

/-- The coordinate `y_1`. -/
abbrev Y1 : Fin 1 ⊕ Fin 1 := Sum.inr 0

/-- The entry of an element of `O^+_2(K)` in the row `i` and the column `j`. -/
def ent (g : PlusTypeOrthogonalGroupsOverFiniteFields 1 K) (i j : Fin 1 ⊕ Fin 1) : K :=
  (g.val.val : Matrix _ _ K) i j

/-- The entries of a product of two elements of `O^+_2(K)`. -/
theorem ent_mul (g h : PlusTypeOrthogonalGroupsOverFiniteFields 1 K) (i j : Fin 1 ⊕ Fin 1) :
    ent K (g * h) i j = ent K g i X1 * ent K h X1 j + ent K g i Y1 * ent K h Y1 j := by
  simp [ent, Matrix.mul_apply, Fintype.sum_sum_type]

/-- An isometry `[[p, q], [r, s]]` of `x_1 y_1` satisfies `pr = 0`, `qs = 0`, and `ps + qr = 1`. -/
theorem ent_relations (g : PlusTypeOrthogonalGroupsOverFiniteFields 1 K) :
    ent K g X1 X1 * ent K g Y1 X1 = 0 ∧ ent K g X1 Y1 * ent K g Y1 Y1 = 0 ∧
      ent K g X1 X1 * ent K g Y1 Y1 + ent K g X1 Y1 * ent K g Y1 X1 = 1 := by
  have key : ∀ x y : K, (ent K g X1 X1 * x + ent K g X1 Y1 * y) *
      (ent K g Y1 X1 * x + ent K g Y1 Y1 * y) = x * y := by
    intro x y
    have := g.2 (Sum.elim (fun _ => x) (fun _ => y))
    simpa [PlusTypeOrthogonalGroups.form, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ent]
      using this
  have h10 := key 1 0
  have h01 := key 0 1
  have h11 := key 1 1
  refine ⟨by simpa using h10, by simpa using h01, ?_⟩
  simp only [mul_one, mul_zero, add_zero, zero_add] at h10 h01 h11
  linear_combination h11 - h10 - h01

/-- An element of `O^+_2(K)` is diagonal when its off-diagonal entries vanish. -/
def IsDiag (g : PlusTypeOrthogonalGroupsOverFiniteFields 1 K) : Prop :=
  ent K g X1 Y1 = 0 ∧ ent K g Y1 X1 = 0

/-- An element of `O^+_2(K)` is antidiagonal when its diagonal entries vanish. -/
def IsAnti (g : PlusTypeOrthogonalGroupsOverFiniteFields 1 K) : Prop :=
  ent K g X1 X1 = 0 ∧ ent K g Y1 Y1 = 0

/-- Every element of `O^+_2(K)` is diagonal or antidiagonal. -/
theorem isDiag_or_isAnti (g : PlusTypeOrthogonalGroupsOverFiniteFields 1 K) : IsDiag K g ∨ IsAnti K g := by
  obtain ⟨h1, h2, h3⟩ := ent_relations K g
  rcases mul_eq_zero.mp h1 with hp | hr
  · right
    refine ⟨hp, ?_⟩
    rw [hp, zero_mul, zero_add] at h3
    exact (mul_eq_zero.mp h2).resolve_left (left_ne_zero_of_mul_eq_one h3)
  · left
    refine ⟨?_, hr⟩
    rw [hr, mul_zero, add_zero] at h3
    exact (mul_eq_zero.mp h2).resolve_right (right_ne_zero_of_mul_eq_one h3)

/-- No element of `O^+_2(K)` is both diagonal and antidiagonal. -/
theorem not_isDiag_and_isAnti (g : PlusTypeOrthogonalGroupsOverFiniteFields 1 K) :
    ¬ (IsDiag K g ∧ IsAnti K g) := by
  rintro ⟨⟨hq, hr⟩, ⟨hp, hs⟩⟩
  have := (ent_relations K g).2.2
  rw [hp, hq, zero_mul, zero_mul, add_zero] at this
  exact zero_ne_one this

/-- A product of two elements of `O^+_2(K)` is diagonal exactly when both factors are diagonal or both
are antidiagonal. -/
theorem isDiag_mul (g h : PlusTypeOrthogonalGroupsOverFiniteFields 1 K) :
    IsDiag K (g * h) ↔ (IsDiag K g ↔ IsDiag K h) := by
  have hgh := not_isDiag_and_isAnti K (g * h)
  rcases isDiag_or_isAnti K g with ⟨gq, gr⟩ | ⟨gp, gs⟩ <;>
    rcases isDiag_or_isAnti K h with ⟨hq, hr⟩ | ⟨hp, hs⟩
  · have hd : IsDiag K (g * h) := ⟨by rw [ent_mul, gq, hq]; ring, by rw [ent_mul, gr, hr]; ring⟩
    exact ⟨fun _ => ⟨fun _ => ⟨hq, hr⟩, fun _ => ⟨gq, gr⟩⟩, fun _ => hd⟩
  · have ha : IsAnti K (g * h) := ⟨by rw [ent_mul, gq, hp]; ring, by rw [ent_mul, gr, hs]; ring⟩
    have hn := not_isDiag_and_isAnti K h
    exact ⟨fun hd => absurd ⟨hd, ha⟩ hgh, fun hiff => absurd ⟨hiff.1 ⟨gq, gr⟩, ⟨hp, hs⟩⟩ hn⟩
  · have ha : IsAnti K (g * h) := ⟨by rw [ent_mul, gp, hr]; ring, by rw [ent_mul, gs, hq]; ring⟩
    have hn := not_isDiag_and_isAnti K g
    exact ⟨fun hd => absurd ⟨hd, ha⟩ hgh, fun hiff => absurd ⟨hiff.2 ⟨hq, hr⟩, ⟨gp, gs⟩⟩ hn⟩
  · have hd : IsDiag K (g * h) := ⟨by rw [ent_mul, gp, hs]; ring, by rw [ent_mul, gs, hp]; ring⟩
    have hng := not_isDiag_and_isAnti K g
    have hnh := not_isDiag_and_isAnti K h
    exact ⟨fun _ => ⟨fun h' => absurd ⟨h', ⟨gp, gs⟩⟩ hng, fun h' => absurd ⟨h', ⟨hp, hs⟩⟩ hnh⟩,
      fun _ => hd⟩

/-- The identity of `O^+_2(K)` is diagonal. -/
theorem isDiag_one : IsDiag K (1 : PlusTypeOrthogonalGroupsOverFiniteFields 1 K) := by
  simp [IsDiag, ent]

/-- An element of `O^+_2(K)` and its inverse are both diagonal or both not. -/
theorem isDiag_inv (g : PlusTypeOrthogonalGroupsOverFiniteFields 1 K) :
    IsDiag K g⁻¹ ↔ IsDiag K g := by
  have := isDiag_mul K g g⁻¹
  rw [mul_inv_cancel] at this
  have h1 := this.mp (isDiag_one K)
  exact h1.symm

/-- The diagonal elements of `O^+_2(K)`, a subgroup. -/
def diagSubgroup : Subgroup (PlusTypeOrthogonalGroupsOverFiniteFields 1 K) where
  carrier := {g | IsDiag K g}
  mul_mem' := fun {g h} hg hh => (isDiag_mul K g h).mpr ⟨fun _ => hh, fun _ => hg⟩
  one_mem' := isDiag_one K
  inv_mem' := fun {g} hg => (isDiag_inv K g).mpr hg

/-- Every commutator of `O^+_2(K)` is diagonal. -/
theorem commutator_le_diag : commutator (PlusTypeOrthogonalGroupsOverFiniteFields 1 K) ≤ diagSubgroup K := by
  rw [commutator_def, Subgroup.commutator_le]
  intro g _ h _
  show IsDiag K (g * h * g⁻¹ * h⁻¹)
  rw [isDiag_mul, isDiag_mul, isDiag_mul, isDiag_inv, isDiag_inv]
  tauto

/-- Two diagonal elements of `O^+_2(K)` commute. -/
theorem diag_comm {g h : PlusTypeOrthogonalGroupsOverFiniteFields 1 K} (hg : IsDiag K g) (hh : IsDiag K h) :
    g * h = h * g := by
  obtain ⟨gq, gr⟩ := hg
  obtain ⟨hq, hr⟩ := hh
  apply Subtype.ext
  apply Units.ext
  ext i j
  have e1 := ent_mul K g h i j
  have e2 := ent_mul K h g i j
  simp only [ent] at e1 e2 gq gr hq hr
  change ((g * h).val.val : Matrix _ _ K) i j = ((h * g).val.val : Matrix _ _ K) i j
  rw [e1, e2]
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [gq, gr, hq, hr, mul_comm]

/-- The group `O^+_2(K)` is solvable: its commutator subgroup consists of diagonal matrices, which
commute. -/
theorem isSolvableGroup_one : IsSolvableGroup (PlusTypeOrthogonalGroupsOverFiniteFields 1 K) := by
  refine ⟨⟨2, ?_⟩⟩
  rw [eq_bot_iff, derivedSeries_succ, derivedSeries_one]
  refine (Subgroup.commutator_mono (commutator_le_diag K) (commutator_le_diag K)).trans ?_
  rw [Subgroup.commutator_le]
  intro g hg h hh
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact diag_comm K hg hh

end Two

end Catalogue.PlusTypeOrthogonalGroupsOverFiniteFields
