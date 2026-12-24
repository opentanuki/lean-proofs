import Catalogue.MclaughlinGroup
import Catalogue.Properties.Support.SimpleGroups

/-! The properties of the McLaughlin group `McL` that the record O000529 asserts.

* `McL` is perfect (`isPerfectGroup`): each standard generator is a commutator of two
  elements given by words in the standard generators, found with GAP, the computer algebra
  system for computational group theory, and checked here by evaluating the words.
* `McL` is not abelian (`not_isCommutative`), since `ab ≠ ba`, hence not cyclic
  (`not_isCyclicGroup`); being perfect and nontrivial, it is not solvable
  (`not_isSolvableGroup`), hence not nilpotent (`not_isNilpotentGroup`).
-/

namespace Catalogue.MclaughlinGroup

open Catalogue.Properties OpenTanuki.GroupTheory

/-- Words `x_a, y_a, x_b, y_b` in the standard generators with `a = [x_a, y_a]` and
`b = [x_b, y_b]`, where `[x, y] := xyx⁻¹y⁻¹`. -/
def commutatorWords : List (List (GroupWord 2 × GroupWord 2)) :=
  [[([(1, true), (0, true), (1, true), (1, true), (0, true), (1, true), (1, true), (0, true), (1, false), (1, false), (0, true), (1, true), (1, true), (0, true), (1, false), (1, false), (0, true), (1, true), (1, true), (0, true), (1, true), (0, true), (1, false), (0, true), (1, true), (0, true), (0, true), (1, true), (1, true), (0, true), (1, false), (0, true), (1, false), (1, false), (0, true), (1, false), (1, false), (0, true), (1, false), (0, true), (1, true), (0, true), (1, false), (1, false), (0, true), (1, false), (0, true), (1, false), (0, true), (1, false), (1, false), (0, true), (1, true), (1, true), (0, true), (1, true), (0, true), (1, false), (1, false), (0, true), (1, true), (1, true), (0, true), (1, true), (1, true), (0, true), (1, false), (1, false), (0, true), (1, false), (1, false), (0, true), (1, false), (0, true), (1, true), (0, true), (1, true), (0, true), (1, false), (1, false), (0, true), (1, false), (0, true), (1, true), (0, true), (1, true), (0, false), (1, false), (0, false), (1, false), (1, false), (0, false), (1, false), (0, false), (1, false), (0, false), (1, false), (1, false), (0, false), (1, false), (0, false), (1, false), (0, true), (1, true), (0, true), (1, true), (0, true), (1, true), (0, true), (1, true)],
    [(1, true), (0, true), (0, true), (0, true), (1, false), (1, false), (0, false), (1, false), (0, false), (1, true), (0, true), (0, true), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (1, true), (1, true)])],
   [([(1, true), (1, true), (0, true), (1, true), (0, true), (1, true), (0, true), (1, false), (1, false), (0, true), (1, true), (1, true), (0, true), (1, false), (0, true), (1, false), (1, false), (1, false), (0, true), (1, false), (1, false), (0, true), (1, true), (1, true), (1, true), (0, true), (1, true), (0, true), (1, true), (0, true), (1, false), (1, false), (0, true), (1, true), (1, true), (0, true), (1, true), (1, true), (0, true), (1, false), (0, true), (1, false), (0, true), (1, true), (0, true), (1, true), (1, true), (0, true), (1, false), (1, false), (0, true), (1, false), (0, true), (1, false), (0, true), (1, true), (0, true), (1, false), (0, true), (1, true)],
    [(0, false), (1, true), (1, true), (1, true), (0, false), (1, false), (1, false), (0, true), (0, true), (1, true), (0, false), (0, false), (1, true), (0, false), (1, true), (1, true), (0, true), (1, true), (0, false), (1, true)])]]

/-- The standard generators are the commutators of the listed words. -/
theorem commutatorWordCheck_eq_true :
    SimpleGroups.commutatorWordCheck generators commutatorWords = true := by
  decide +kernel

/-- The group `McL` is perfect. -/
theorem isPerfectGroup : IsPerfectGroup MclaughlinGroup :=
  SimpleGroups.isPerfectGroup_of_commutatorWordCheck generators commutatorWords
    commutatorWordCheck_eq_true

/-- The group `McL` is not abelian, since its standard generators satisfy `ab ≠ ba`. -/
theorem not_isCommutative : ¬ IsCommutative MclaughlinGroup :=
  SimpleGroups.not_isCommutative_of_generators generators (i := ⟨0, by decide⟩)
    (j := ⟨1, by decide⟩) (by decide +kernel)

/-- The group `McL` is not cyclic. -/
theorem not_isCyclicGroup : ¬ IsCyclicGroup MclaughlinGroup :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative not_isCommutative

/-- The group `McL` is not solvable, since it is perfect and nontrivial. -/
theorem not_isSolvableGroup : ¬ IsSolvableGroup MclaughlinGroup := by
  have := SimpleGroups.nontrivial_of_not_isCommutative not_isCommutative
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup isPerfectGroup

/-- The group `McL` is not nilpotent, since it is not solvable. -/
theorem not_isNilpotentGroup : ¬ IsNilpotentGroup MclaughlinGroup :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup not_isSolvableGroup

end Catalogue.MclaughlinGroup
