import Catalogue.GeneralLinearGroupsOverFiniteFields
import Catalogue.Properties.Support.GroupFamiliesLinear
import Catalogue.Properties.Support.GroupFamiliesAffine

/-! The properties of the general linear groups `GL_n(q)` that the record O000729 asserts: `GL_1(q)`
is abelian, cyclic, nilpotent, solvable, and supersolvable; for `n ≥ 2` the group is neither abelian,
cyclic, nor nilpotent; `GL_2(q)` is solvable for `q ≤ 3`, and neither simple nor perfect; for
`n ≥ 3` the group is not solvable, hence not supersolvable, and `GL_n(2)` is perfect. In Lean
`GL_n(K)` is Mathlib's `GL (Fin n) K` over a field `K`. It contains `SL_n(K)`, the kernel of the
determinant, which is perfect for `n ≥ 3`; the statements for `GL_2(q)` with `q ≤ 3` come from the
computations in `SL_2(𝔽_2)` and `SL_2(𝔽_3)`. -/

namespace Catalogue.GeneralLinearGroupsOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies Catalogue.Properties.GroupFamiliesMatrices
  Catalogue.Properties.GroupFamiliesLinear Matrix

variable (n : ℕ) (K : Type) [Field K]

/-- The group `GL_1(K)` is abelian. -/
theorem isCommutative_one : IsCommutative (GeneralLinearGroupsOverFiniteFields 1 K) :=
  isCommutative_of_comm GroupFamiliesAffine.gl_one_comm

/-- Let `n ≥ 2`. Then `GL_n(K)` is not abelian: the transvections `1 + e_{12}` and `1 + e_{21}` do not
commute. -/
theorem not_isCommutative (hn : 2 ≤ n) : ¬ IsCommutative (GeneralLinearGroupsOverFiniteFields n K) :=
  not_isCommutative_of_mul_ne
    (transvectionGL_mul_ne (K := K) (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by simp [Fin.ext_iff]))

/-- Let `K` be a finite field. Then `GL_1(K) ≅ K^×` is cyclic. -/
theorem isCyclicGroup_one [Finite K] : IsCyclicGroup (GeneralLinearGroupsOverFiniteFields 1 K) :=
  GroupFamiliesAffine.isCyclic_gl_one

/-- Let `n ≥ 2`. Then `GL_n(K)` is not cyclic. -/
theorem not_isCyclicGroup (hn : 2 ≤ n) : ¬ IsCyclicGroup (GeneralLinearGroupsOverFiniteFields n K) :=
  not_isCyclicGroup_of_not_isCommutative (not_isCommutative n K hn)

/-- The group `GL_1(K)` is nilpotent. -/
theorem isNilpotentGroup_one : IsNilpotentGroup (GeneralLinearGroupsOverFiniteFields 1 K) :=
  isNilpotentGroup_of_comm GroupFamiliesAffine.gl_one_comm

/-- Let `n ≥ 2` and let `K` be a finite field. Then `GL_n(K)` is not nilpotent, since it contains
`SL_n(K)`, which is not nilpotent. -/
theorem not_isNilpotentGroup [Fintype K] [DecidableEq K] (hn : 2 ≤ n) :
    ¬ IsNilpotentGroup (GeneralLinearGroupsOverFiniteFields n K) := fun h =>
  not_isNilpotentGroup_SL (K := K) hn
    (IsNilpotentGroup.of_injective SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective h)

/-- The group `GL_1(K)` is solvable. -/
theorem isSolvableGroup_one : IsSolvableGroup (GeneralLinearGroupsOverFiniteFields 1 K) :=
  isSolvableGroup_of_comm GroupFamiliesAffine.gl_one_comm

/-- Let `K` be a finite field with at most three elements. Then `GL_2(K)` is solvable: `SL_2(K)` is
solvable, by computation in `SL_2(𝔽_2)` and `SL_2(𝔽_3)`, and the quotient `K^×` is abelian. -/
theorem isSolvableGroup_two [Fintype K] (hK : Fintype.card K ≤ 3) :
    IsSolvableGroup (GeneralLinearGroupsOverFiniteFields 2 K) :=
  isSolvableGroup_GL_of_SL (isSolvableGroup_SL2_of_card_le_three hK)

/-- Let `n ≥ 3`. Then `GL_n(K)` is not solvable, since it contains the perfect group `SL_n(K)`. -/
theorem not_isSolvableGroup (hn : 3 ≤ n) : ¬ IsSolvableGroup (GeneralLinearGroupsOverFiniteFields n K) :=
  fun h => not_isSolvableGroup_SL (K := K) hn
    (IsSolvableGroup.of_injective SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective h)

/-- Let `K` be a finite field. Then `GL_1(K)` is supersolvable, since it is cyclic. -/
theorem isSupersolvableGroup_one [Finite K] :
    IsSupersolvableGroup (GeneralLinearGroupsOverFiniteFields 1 K) :=
  have : IsCyclic (GL (Fin 1) K) := GroupFamiliesAffine.isCyclic_gl_one
  isSupersolvableGroup_of_isCyclic

/-- Let `n ≥ 3`. Then `GL_n(K)` is not supersolvable, since it is not solvable. -/
theorem not_isSupersolvableGroup (hn : 3 ≤ n) :
    ¬ IsSupersolvableGroup (GeneralLinearGroupsOverFiniteFields n K) :=
  not_isSupersolvableGroup_of_not_isSolvableGroup (not_isSolvableGroup n K hn)

/-- Let `K` be a finite field with at least three elements. Then `GL_n(K)` contains the diagonal
matrix `diag(α, 1, …, 1)` of determinant `α ≠ 1`. -/
theorem exists_det_ne_one [Fintype K] [DecidableEq K] (hn : 1 ≤ n) (hK : 3 ≤ Fintype.card K) :
    ∃ g : GL (Fin n) K, GeneralLinearGroup.det g ≠ 1 := by
  obtain ⟨α, h0, h1⟩ := GroupFamiliesAffine.exists_ne_zero_ne_one hK
  refine ⟨diagGL (Function.update 1 ⟨0, by omega⟩ (Units.mk0 α h0)), fun h => h1 ?_⟩
  have := congrArg Units.val h
  rw [GeneralLinearGroup.val_det_apply] at this
  simp only [diagGL, det_diagonal] at this
  rw [Finset.prod_eq_single ⟨0, by omega⟩ (fun b _ hb => by simp [hb]) (by simp)] at this
  simpa using this

/-- Let `K` be a finite field. Then `GL_2(K)` is not simple: for `|K| ≤ 3` it is solvable and not
abelian, and for `|K| ≥ 4` the kernel `SL_2(K)` of the determinant is a proper nontrivial normal
subgroup. -/
theorem not_isSimpleGroup_two [Fintype K] [DecidableEq K] :
    ¬ IsSimpleGroup (GeneralLinearGroupsOverFiniteFields 2 K) := by
  rcases Nat.lt_or_ge (Fintype.card K) 4 with hK | hK
  · exact not_isSimpleGroup_of_isSolvableGroup (isSolvableGroup_two K (by omega))
      (not_isCommutative 2 K le_rfl)
  · obtain ⟨g', hg'⟩ := exists_det_ne_one 2 K (by norm_num) (by omega)
    refine not_isSimpleGroup_of_hom GeneralLinearGroup.det
      (g := transvectionGL (0 : Fin 2) 1 (by decide) 1)
      (fun h => ?_) ?_ hg'
    · have := congrArg (fun g : GL (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) 0 1) h
      simp [transvection_apply] at this
    · apply Units.ext
      rw [GeneralLinearGroup.val_det_apply, transvectionGL_val, det_transvection_of_ne _ _ (by decide),
        Units.val_one]

/-- Let `K` be a finite field. Then `GL_2(K)` is not perfect: for `|K| ≤ 3` it is solvable and
nontrivial, and for `|K| ≥ 4` the determinant maps it onto the nontrivial abelian group `K^×`. -/
theorem not_isPerfectGroup_two [Fintype K] [DecidableEq K] :
    ¬ IsPerfectGroup (GeneralLinearGroupsOverFiniteFields 2 K) := by
  rcases Nat.lt_or_ge (Fintype.card K) 4 with hK | hK
  · have : Nontrivial (GL (Fin 2) K) :=
      SimpleGroups.nontrivial_of_not_isCommutative (not_isCommutative 2 K le_rfl)
    exact not_isPerfectGroup_of_isSolvableGroup (isSolvableGroup_two K (by omega))
  · obtain ⟨g', hg'⟩ := exists_det_ne_one 2 K (by norm_num) (by omega)
    exact not_isPerfectGroup_of_hom GeneralLinearGroup.det mul_comm hg'

/-- Let `n ≥ 3` and let `K` be a field with two elements. Then `GL_n(K) = SL_n(K)` is perfect, since
every invertible matrix over `K` has determinant `1`. -/
theorem isPerfectGroup_of_card_two [Fintype K] [DecidableEq K] (hn : 3 ≤ n) (hK : Fintype.card K = 2) :
    IsPerfectGroup (GeneralLinearGroupsOverFiniteFields n K) := by
  have hsurj : Function.Surjective (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) K → GL (Fin n) K) := by
    intro g
    have hdet : GeneralLinearGroup.det g = 1 := by
      have : Subsingleton Kˣ := by
        rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_units, hK]
      exact Subsingleton.elim _ _
    obtain ⟨s, hs⟩ := (SpecialLinearGroup.range_toGL_eq_ker_det (n := Fin n) (R := K)).ge hdet
    exact ⟨s, hs⟩
  have : Group.IsPerfect (SpecialLinearGroup (Fin n) K) := isPerfectGroup_SL hn
  exact Group.IsPerfect.ofSurjective (f := SpecialLinearGroup.toGL) hsurj

end Catalogue.GeneralLinearGroupsOverFiniteFields
