import Catalogue.HigmanSimsGroup
import Catalogue.Properties.Support.SimpleGroups

/-! The properties of the Higman-Sims group `HS` that the record O000528 asserts.

* `HS` is perfect (`isPerfectGroup`): each standard generator is a commutator of two
  elements given by words in the standard generators, found with GAP, the computer algebra
  system for computational group theory, and checked here by evaluating the words.
* `HS` is not abelian (`not_isCommutative`), since `ab ≠ ba`, hence not cyclic
  (`not_isCyclicGroup`); being perfect and nontrivial, it is not solvable
  (`not_isSolvableGroup`), hence not nilpotent (`not_isNilpotentGroup`).
-/

namespace Catalogue.HigmanSimsGroup

open Catalogue.Properties OpenTanuki.GroupTheory

/-- Words `x_a, y_a, x_b, y_b` in the standard generators with `a = [x_a, y_a]` and
`b = [x_b, y_b]`, where `[x, y] := xyx⁻¹y⁻¹`. -/
def commutatorWords : List (List (GroupWord 2 × GroupWord 2)) :=
  [[([(0, false), (1, true), (0, false), (1, true), (1, true), (0, false), (1, false), (1, false), (0, false), (1, false), (0, false), (1, true), (0, false), (1, true), (0, false), (1, false), (0, false), (1, true), (0, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (0, false), (1, true), (0, false), (1, false), (1, false), (0, false), (1, false), (0, false), (1, false), (0, false), (1, false), (1, false), (0, false), (1, true), (0, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, false), (1, false), (1, false), (0, true), (1, true), (1, true), (0, true), (1, false), (1, false), (0, true), (1, false), (0, true), (1, false), (1, false), (0, true), (1, true), (1, true), (0, true), (1, true), (0, true), (1, true)],
    [(0, true), (1, true), (0, true), (0, true), (1, true), (1, true), (0, false), (1, false), (1, false), (0, false), (0, false), (1, true), (0, true), (1, true), (1, true), (0, true), (1, false), (0, false), (0, false), (0, false)])],
   [([(1, false), (0, false), (1, true), (1, true), (0, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, false), (1, false), (1, false), (0, false), (1, false), (0, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, false), (1, true), (1, true), (1, true), (0, false), (1, true), (0, false), (1, true), (1, true), (0, false), (1, false), (0, true), (1, false), (1, false), (0, true), (1, false)],
    [(0, false), (1, false), (0, true), (1, true), (0, true), (1, true), (0, false), (1, false), (0, false), (1, false), (1, false), (0, true), (1, false), (0, true), (0, true), (0, true), (1, true), (0, false)])]]

/-- The standard generators are the commutators of the listed words. -/
theorem commutatorWordCheck_eq_true :
    SimpleGroups.commutatorWordCheck generators commutatorWords = true := by
  decide +kernel

/-- The group `HS` is perfect. -/
theorem isPerfectGroup : IsPerfectGroup HigmanSimsGroup :=
  SimpleGroups.isPerfectGroup_of_commutatorWordCheck generators commutatorWords
    commutatorWordCheck_eq_true

/-- The group `HS` is not abelian, since its standard generators satisfy `ab ≠ ba`. -/
theorem not_isCommutative : ¬ IsCommutative HigmanSimsGroup :=
  SimpleGroups.not_isCommutative_of_generators generators (i := ⟨0, by decide⟩)
    (j := ⟨1, by decide⟩) (by decide +kernel)

/-- The group `HS` is not cyclic. -/
theorem not_isCyclicGroup : ¬ IsCyclicGroup HigmanSimsGroup :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative not_isCommutative

/-- The group `HS` is not solvable, since it is perfect and nontrivial. -/
theorem not_isSolvableGroup : ¬ IsSolvableGroup HigmanSimsGroup := by
  have := SimpleGroups.nontrivial_of_not_isCommutative not_isCommutative
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup isPerfectGroup

/-- The group `HS` is not nilpotent, since it is not solvable. -/
theorem not_isNilpotentGroup : ¬ IsNilpotentGroup HigmanSimsGroup :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup not_isSolvableGroup

end Catalogue.HigmanSimsGroup
