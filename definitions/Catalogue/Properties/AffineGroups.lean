import Catalogue.Properties.Families.EuclideanAndAffineGroups
import Catalogue.Properties.Support.UnprovedFoundations

/-! The properties of the affine groups `AGL_n` that the record O000868 asserts. The group
`AGL_n` consists of the matrices `[[A, b], [0, 1]]` of degree `n + 1` with `A` invertible.

* `AGL_n` is not abelian for `n ≥ 2` over a nonzero ring (`not_isAbelianAlgGroup`): the shear
  `(1 + E_12, 0)` and the translation `(1, e_2)` do not commute.
* `AGL_n` is connected over every integral domain, more generally than over a field
  (`isConnectedAlgGroup`).
* `AGL_n` over a field is not reductive for `n ≥ 1` (`not_isReductiveAlgGroup`): the translations
  form a connected unipotent normal subgroup. -/

namespace Catalogue.AffineGroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties

universe u v

/-- Let `n ≥ 2` and let `R` be a nonzero commutative ring. Then the affine group `AGL_n` over `R`
is not abelian, since the shear `(1 + E_12, 0)` and the translation `(1, e_2)` do not commute. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 2 ≤ n) (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (AffineGroups.{u, u} n R) := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have hmem : transvectionGL _ _ h01 (1 : R) ∈ (MatrixAlgGroup.generalLinear.{u, u} R n).points R := by
    rw [MatrixAlgGroup.points_generalLinear]
    exact Subgroup.mem_top _
  refine not_isAbelianAlgGroup_of_mem (affineGL_mem _ hmem 0)
    (affineGL_mem _ (Subgroup.one_mem _) (Pi.single ⟨1, by omega⟩ 1)) (affineGL_mul_ne ?_)
  intro h
  have := congrFun h ⟨0, by omega⟩
  simp [Matrix.transvection] at this

/-- Let `n ≥ 1` and let `R` be an integral domain. Then the affine group `AGL_n` over `R` is
connected. -/
theorem isConnectedAlgGroup (n : ℕ) (R : Type u) [CommRing R] [IsDomain R] :
    IsConnectedAlgGroup (AffineGroups.{u, u} n R) :=
  affine_generalLinear_isConnectedAlgGroup

/-- Let `n ≥ 1` and let `F` be a field. Then the affine group `AGL_n` over `F` is not reductive:
over an algebraic closure of `F` the translations form a connected unipotent normal subgroup with
a point other than the identity. -/
theorem not_isReductiveAlgGroup {n : ℕ} (hn : 1 ≤ n) (F : Type u) [Field F] :
    ¬ IsReductiveAlgGroup (AffineGroups.{u, u} n F) :=
  not_isReductiveAlgGroup_affine hn _

end Catalogue.AffineGroups
