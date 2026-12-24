import Catalogue.AffineGroupsOfTheLine
import Catalogue.Properties.Support.GroupFamiliesAffine

/-! The properties of the affine groups `AGL_1(q)` of the maps `x ↦ αx + β` of `𝔽_q`, `α ≠ 0`, that
the record O000715 asserts: `AGL_1(q)` is solvable, supersolvable when `q` is a prime, and for
`q ≥ 3` neither abelian, nilpotent, nor simple; it is not perfect. In Lean `AGL_1(K)` is the group
of the matrices `[[α, β], [0, 1]]` over a field `K`, the points of the framework's affine extension
of `GL_1`, which is the affine group `affineSubgroup ⊤` of the support module. The translations
`x ↦ x + β` form the kernel of the linear part `[[α, β], [0, 1]] ↦ α`. -/

namespace Catalogue.AffineGroupsOfTheLine

open Catalogue.Properties Catalogue.Properties.GroupFamilies Catalogue.Properties.GroupFamiliesAffine
  OpenTanuki.AlgebraicGroups.MatrixAlgGroup

variable (K : Type) [Field K]

/-- The group `AGL_1(K)` is the affine group of `GL_1(K)`. -/
noncomputable def equivAffineSubgroup :
    AffineGroupsOfTheLine K ≃* affineSubgroup (⊤ : Subgroup (GL (Fin 1) K)) :=
  MulEquiv.subgroupCongr (points_affine_generalLinear_eq (S := K) (n := 1))

/-- Let `K` be a field. Then `AGL_1(K)` is solvable: the translations form an abelian normal subgroup
with the abelian quotient `K^×`. -/
theorem isSolvableGroup : IsSolvableGroup (AffineGroupsOfTheLine K) :=
  (isSolvableGroup_congr (equivAffineSubgroup K)).2 (isSolvableGroup_one ⊤)

/-- Let `K` be a finite field with a prime number `q` of elements. Then `AGL_1(K)` is
supersolvable: the translations form a normal subgroup of prime order `q` with the cyclic quotient
`K^×`. -/
theorem isSupersolvableGroup [Finite K] (hK : (Nat.card K).Prime) :
    IsSupersolvableGroup (AffineGroupsOfTheLine K) :=
  (isSupersolvableGroup_congr (equivAffineSubgroup K)).2 (isSupersolvableGroup_one ⊤ hK)

/-- Let `K` be a finite field with at least three elements. Then some element `B ≠ 1` of
`GL_1(K)` exists, the scalar of some `α ∉ {0, 1}`. -/
theorem exists_ne_one [Fintype K] [DecidableEq K] (hK : 3 ≤ Fintype.card K) :
    ∃ b : GL (Fin 1) K, b ≠ 1 := by
  obtain ⟨α, h0, h1⟩ := exists_ne_zero_ne_one hK
  exact ⟨scalarGL (Units.mk0 α h0), scalarGL_ne_one (fun e => h1 (by simpa using congrArg Units.val e))⟩

/-- Let `K` be a finite field with at least three elements. Then `AGL_1(K)` is not abelian: a
multiplication `x ↦ αx` with `α ≠ 1` does not commute with the translation `x ↦ x + 1`. -/
theorem not_isCommutative [Fintype K] [DecidableEq K] (hK : 3 ≤ Fintype.card K) :
    ¬ IsCommutative (AffineGroupsOfTheLine K) := by
  obtain ⟨b, hb⟩ := exists_ne_one K hK
  rw [isCommutative_congr (equivAffineSubgroup K)]
  exact not_isCommutative_one ⊤ b (Subgroup.mem_top b) hb

/-- Let `K` be a finite field with at least three elements. Then `AGL_1(K)` is not nilpotent: the
iterated commutators of the translation `x ↦ x + 1` and a multiplication `x ↦ αx` with `α ≠ 1` are
the translations by `(1 - α)^k ≠ 0`. -/
theorem not_isNilpotentGroup [Fintype K] [DecidableEq K] (hK : 3 ≤ Fintype.card K) :
    ¬ IsNilpotentGroup (AffineGroupsOfTheLine K) := by
  obtain ⟨b, hb⟩ := exists_ne_one K hK
  rw [isNilpotentGroup_congr (equivAffineSubgroup K)]
  exact not_isNilpotentGroup_one ⊤ b (Subgroup.mem_top b) hb

/-- Let `K` be a finite field with at least three elements. Then `AGL_1(K)` is not simple: the
translations form a proper nontrivial normal subgroup. -/
theorem not_isSimpleGroup [Fintype K] [DecidableEq K] (hK : 3 ≤ Fintype.card K) :
    ¬ IsSimpleGroup (AffineGroupsOfTheLine K) := by
  obtain ⟨b, hb⟩ := exists_ne_one K hK
  rw [isSimpleGroup_congr (equivAffineSubgroup K)]
  exact GroupFamiliesAffine.not_isSimpleGroup ⊤ le_rfl b (Subgroup.mem_top b) hb

/-- Let `K` be a field. Then `AGL_1(K)` is not perfect, since it is solvable and nontrivial. -/
theorem not_isPerfectGroup : ¬ IsPerfectGroup (AffineGroupsOfTheLine K) := by
  rw [isPerfectGroup_congr (equivAffineSubgroup K)]
  have : Nontrivial (affineSubgroup (⊤ : Subgroup (GL (Fin 1) K))) :=
    ⟨⟨trans ⊤ (fun _ => 1), 1, fun h => by
      rw [← trans_zero ⊤] at h
      have := congrFun (trans_injective ⊤ h) 0
      simp at this⟩⟩
  exact not_isPerfectGroup_of_isSolvableGroup (isSolvableGroup_one ⊤)

end Catalogue.AffineGroupsOfTheLine
