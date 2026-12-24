import Catalogue.Properties.Families.EuclideanAndAffineGroups
import Catalogue.Properties.Support.UnprovedFoundations

/-! The properties of the rigid motion group `SE(3)` that the record O000870 asserts, and the
Lie-algebra relationship of the Lie algebra `𝔰𝔢(3)` of twists, O000324, with it.

* `SE(3)` is not abelian over a nonzero ring (`not_isAbelianAlgGroup`): the quarter turn about
  the third axis and the translation by `e_1` do not commute.
* The real group `SE(3)` is not compact (`not_isCompactAlgGroup`).
* `SE(3)` over a field is not reductive (`not_isReductiveAlgGroup`): the translations form a
  connected unipotent normal subgroup.
* The Lie algebra of `SE(3)` over a commutative ring in which `2` is not a zero divisor is
  `𝔰𝔢(3)` (`nonempty_lieAlgebraEquiv`). -/

namespace Catalogue.RigidMotionGroup

open OpenTanuki.AlgebraicGroups Catalogue.Properties

universe u v

/-- Let `R` be a nonzero commutative ring. Then the rigid motion group `SE(3)` over `R` is not
abelian, since the quarter turn `A` about the third axis, with `Ae_1 = e_2`, and the translation
by `e_1` do not commute. -/
theorem not_isAbelianAlgGroup (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (RigidMotionGroup.{u, u} R) :=
  not_isAbelianAlgGroup_affine_of_quarterTurn (S := R) (n := 3) (by omega) _
    (quarterTurnGL (by simp)) rfl (quarterTurnGL_mem _)

/-- The rigid motion group `SE(3)` over `ℝ` is not compact: its real points contain the
translations by `t e_1` for every real `t`. -/
theorem not_isCompactAlgGroup : ¬ IsCompactAlgGroup (RigidMotionGroup.{0, 0} ℝ) :=
  not_isCompactAlgGroup_affine (n := 3) (by omega) _

/-- Let `R` be a commutative ring in which `2` is not a zero divisor. Then the Lie algebra of the
rigid motion group `SE(3)` over `R` is isomorphic to the Lie algebra `𝔰𝔢(3)_R` of twists. -/
theorem nonempty_lieAlgebraEquiv (R : Type u) [CommRing R] (h2 : IsLeftRegular (2 : R)) :
    Nonempty ((RigidMotionGroup.{u, u} R).lieAlgebra R ≃ₗ⁅R⁆ Se3LieAlgebra R) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_specialEuclidean_three R h2⟩

/-- Let `F` be a field. Then the rigid motion group `SE(3)` over `F` is not reductive: over an
algebraic closure of `F` the translations form a connected unipotent normal subgroup with a point
other than the identity. -/
theorem not_isReductiveAlgGroup (F : Type u) [Field F] :
    ¬ IsReductiveAlgGroup (RigidMotionGroup.{u, u} F) :=
  not_isReductiveAlgGroup_affine (by norm_num) _

end Catalogue.RigidMotionGroup
