import Catalogue.MathieuGroupM11
import Catalogue.Properties.Support.SimpleGroups
import Catalogue.Data.MathieuGroupM11

/-! The properties of the Mathieu group `M_{11}` that the record O000519 asserts.

* `M_{11}` is perfect (`isPerfectGroup`): each standard generator is a commutator of two
  elements given by words in the standard generators, found with GAP, the computer algebra
  system for computational group theory, and checked here by evaluating the words.
* `M_{11}` is not abelian (`not_isCommutative`), since `ab ≠ ba`, hence not cyclic
  (`not_isCyclicGroup`); being perfect and nontrivial, it is not solvable
  (`not_isSolvableGroup`), hence not nilpotent (`not_isNilpotentGroup`).
* `M_{11}` has order 7920 (`natCard`), by the verified Schreier-Sims checker applied to a base and
  strong generating set.
-/

namespace Catalogue.MathieuGroupM11

open Catalogue.Properties OpenTanuki.GroupTheory

/-- Words `x_a, y_a, x_b, y_b` in the standard generators with `a = [x_a, y_a]` and
`b = [x_b, y_b]`, where `[x, y] := xyx⁻¹y⁻¹`. -/
def commutatorWords : List (List (GroupWord 2 × GroupWord 2)) :=
  [[([(1, true), (0, true), (1, true), (1, true), (0, true), (1, true), (0, true), (1, false), (0, true), (1, false), (0, true), (1, true), (1, true), (0, true), (1, false)],
    [(0, true), (1, true), (1, true), (1, true), (0, false), (1, true), (0, true), (1, true), (0, true), (1, false), (0, true), (0, true), (1, true), (0, false), (1, true), (0, false), (0, false), (1, true), (1, true), (1, true)])],
   [([(1, false), (0, true), (1, false), (0, true), (1, true), (1, true), (0, true), (1, false), (0, true), (1, false), (0, true), (1, true), (1, true), (0, true), (1, false), (0, true), (1, false)],
    [(0, false), (1, false), (1, false), (0, false), (0, false), (0, false), (1, false), (1, false), (0, false), (0, false), (0, false), (0, false), (1, true), (0, false), (0, false), (0, false), (0, false), (1, true), (1, true), (0, true)])]]

/-- The standard generators are the commutators of the listed words. -/
theorem commutatorWordCheck_eq_true :
    SimpleGroups.commutatorWordCheck generators commutatorWords = true := by
  decide +kernel

/-- The group `M_{11}` is perfect. -/
theorem isPerfectGroup : IsPerfectGroup MathieuGroupM11 :=
  SimpleGroups.isPerfectGroup_of_commutatorWordCheck generators commutatorWords
    commutatorWordCheck_eq_true

/-- The group `M_{11}` is not abelian, since its standard generators satisfy `ab ≠ ba`. -/
theorem not_isCommutative : ¬ IsCommutative MathieuGroupM11 :=
  SimpleGroups.not_isCommutative_of_generators generators (i := ⟨0, by decide⟩)
    (j := ⟨1, by decide⟩) (by decide +kernel)

/-- The group `M_{11}` is not cyclic. -/
theorem not_isCyclicGroup : ¬ IsCyclicGroup MathieuGroupM11 :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative not_isCommutative

/-- The group `M_{11}` is not solvable, since it is perfect and nontrivial. -/
theorem not_isSolvableGroup : ¬ IsSolvableGroup MathieuGroupM11 := by
  have := SimpleGroups.nontrivial_of_not_isCommutative not_isCommutative
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup isPerfectGroup

/-- The group `M_{11}` is not nilpotent, since it is not solvable. -/
theorem not_isNilpotentGroup : ¬ IsNilpotentGroup MathieuGroupM11 :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup not_isSolvableGroup

/-- The group `M_{11}` has order `7920`, by the verified Schreier-Sims checker. -/
theorem natCard : Nat.card MathieuGroupM11 = 7920 :=
  (PermGroup.SchreierCertificate.natCard_eq_order generators certificate certificate_check).trans
    (by decide +kernel)

end Catalogue.MathieuGroupM11
