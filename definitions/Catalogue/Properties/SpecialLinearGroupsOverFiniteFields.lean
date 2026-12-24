import Catalogue.SpecialLinearGroupsOverFiniteFields
import Catalogue.Properties.Support.GroupFamiliesMatrices
import Catalogue.Properties.Support.GroupFamiliesLinear
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.LinearCombination

/-! The properties of the special linear groups `SL_n(q)` that the record O000730 asserts: `SL_1(q)`
is trivial, hence abelian, nilpotent, solvable, and perfect, and not simple; for `n ≥ 2` the group
`SL_n(q)` is neither abelian nor nilpotent; `SL_2(q)` is solvable for `q ≤ 3` and perfect for
`q ≥ 4`; and for `n ≥ 3` the group is perfect, hence not solvable. In Lean `SL_n(K)` is Mathlib's
`Matrix.SpecialLinearGroup (Fin n) K` over a field `K`; perfectness for `n ≥ 3` comes from the
transvections, which are commutators and generate `SL_n(K)`, and the statements for `q ≤ 3` from
the computations in `SL_2(𝔽_2)` and `SL_2(𝔽_3)`. -/

namespace Catalogue.SpecialLinearGroupsOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies Catalogue.Properties.GroupFamiliesMatrices
  Catalogue.Properties.GroupFamiliesLinear Matrix

variable (n : ℕ) (K : Type) [Field K]

/-- The group `SL_1(K)` is trivial: a `1 × 1` matrix of determinant `1` is the identity. -/
instance subsingleton_one : Subsingleton (SpecialLinearGroupsOverFiniteFields 1 K) := by
  refine ⟨fun g h => Subtype.ext ?_⟩
  ext i j
  fin_cases i; fin_cases j
  have hg := g.2
  have hh := h.2
  rw [det_fin_one] at hg hh
  simp [hg, hh]

/-- The group `SL_1(K)` is abelian. -/
theorem isCommutative_one : IsCommutative (SpecialLinearGroupsOverFiniteFields 1 K) :=
  isCommutative_of_comm fun _ _ => Subsingleton.elim _ _

/-- The group `SL_1(K)` is nilpotent. -/
theorem isNilpotentGroup_one : IsNilpotentGroup (SpecialLinearGroupsOverFiniteFields 1 K) :=
  isNilpotentGroup_of_comm fun _ _ => Subsingleton.elim _ _

/-- The group `SL_1(K)` is solvable. -/
theorem isSolvableGroup_one : IsSolvableGroup (SpecialLinearGroupsOverFiniteFields 1 K) :=
  isSolvableGroup_of_comm fun _ _ => Subsingleton.elim _ _

/-- The group `SL_1(K)` is perfect. -/
theorem isPerfectGroup_one : IsPerfectGroup (SpecialLinearGroupsOverFiniteFields 1 K) :=
  isPerfectGroup_of_subsingleton

/-- The trivial group `SL_1(K)` is not simple. -/
theorem not_isSimpleGroup_one : ¬ IsSimpleGroup (SpecialLinearGroupsOverFiniteFields 1 K) :=
  not_isSimpleGroup_of_subsingleton

/-- Let `n ≥ 2`. Then the transvections `1 + e_{12}` and `1 + e_{21}` of `SL_n(K)` do not commute. -/
theorem mul_ne (hn : 2 ≤ n) :
    SpecialLinearGroup.transvection (F := K) (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, by omega⟩)
        (by simp [Fin.ext_iff]) 1 *
      SpecialLinearGroup.transvection (i := ⟨1, by omega⟩) (j := ⟨0, by omega⟩)
        (by simp [Fin.ext_iff]) 1 ≠
    SpecialLinearGroup.transvection (F := K) (i := (⟨1, by omega⟩ : Fin n)) (j := ⟨0, by omega⟩)
        (by simp [Fin.ext_iff]) 1 *
      SpecialLinearGroup.transvection (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
        (by simp [Fin.ext_iff]) 1 := fun e =>
  transvection_mul_ne (K := K) (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    (congrArg (fun g : SpecialLinearGroupsOverFiniteFields n K => (g : Matrix (Fin n) (Fin n) K)) e)

/-- Let `n ≥ 2`. Then `SL_n(K)` is not abelian. -/
theorem not_isCommutative (hn : 2 ≤ n) : ¬ IsCommutative (SpecialLinearGroupsOverFiniteFields n K) :=
  not_isCommutative_of_mul_ne (mul_ne n K hn)

/-- A finite field with at least four elements has an element `a ≠ 0` with `a^2 ≠ 1`. -/
theorem exists_sq_ne_one [Fintype K] [DecidableEq K] (hK : 4 ≤ Fintype.card K) :
    ∃ a : K, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  have hsub : (Finset.univ : Finset K) ⊆ {0, 1, -1} := fun a _ => by
    by_cases h0 : a = 0
    · simp [h0]
    · have h := hne a h0
      have : (a - 1) * (a + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h1 | h1
      · simp [sub_eq_zero.1 h1]
      · simp [eq_neg_of_add_eq_zero_left h1]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ] at this
  have := Finset.card_le_three (a := (0 : K)) (b := 1) (c := -1)
  omega

/-- Let `K` be a finite field with at least four elements. Then `SL_2(K)` is perfect: for `a ≠ 0`
with `a^2 ≠ 1`, every transvection is a commutator of a diagonal matrix and a transvection, and the
transvections generate `SL_2(K)`. -/
theorem isPerfectGroup_two [Fintype K] [DecidableEq K] (hK : 4 ≤ Fintype.card K) :
    IsPerfectGroup (SpecialLinearGroupsOverFiniteFields 2 K) := by
  obtain ⟨a, ha, hasq⟩ := exists_sq_ne_one K hK
  exact ⟨SL2.commutator_eq_top ha hasq⟩

/-- Let `n ≥ 2` and let `K` be a finite field. Then `SL_n(K)` is not nilpotent. -/
theorem not_isNilpotentGroup [Fintype K] [DecidableEq K] (hn : 2 ≤ n) :
    ¬ IsNilpotentGroup (SpecialLinearGroupsOverFiniteFields n K) :=
  not_isNilpotentGroup_SL hn

/-- Let `K` be a finite field with at most three elements. Then `SL_2(K)` is solvable, by
computation in `SL_2(𝔽_2)` and `SL_2(𝔽_3)`. -/
theorem isSolvableGroup_two [Fintype K] (hK : Fintype.card K ≤ 3) :
    IsSolvableGroup (SpecialLinearGroupsOverFiniteFields 2 K) :=
  isSolvableGroup_SL2_of_card_le_three hK

/-- Let `n ≥ 3`. Then `SL_n(K)` is perfect: every transvection `1 + c e_{ij}` is the commutator of
`1 + c e_{ik}` and `1 + e_{kj}`, and the transvections generate `SL_n(K)`. -/
theorem isPerfectGroup (hn : 3 ≤ n) : IsPerfectGroup (SpecialLinearGroupsOverFiniteFields n K) :=
  isPerfectGroup_SL hn

/-- Let `n ≥ 3`. Then `SL_n(K)` is not solvable, since it is perfect and nontrivial. -/
theorem not_isSolvableGroup (hn : 3 ≤ n) : ¬ IsSolvableGroup (SpecialLinearGroupsOverFiniteFields n K) :=
  not_isSolvableGroup_SL hn

end Catalogue.SpecialLinearGroupsOverFiniteFields
