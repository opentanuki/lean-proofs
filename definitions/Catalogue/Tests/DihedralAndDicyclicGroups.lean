import Catalogue.DihedralGroups
import Catalogue.DicyclicGroups
import Catalogue.GeneralizedQuaternionGroups
import Catalogue.DihedralGroupAlgebras
import Catalogue.QuaternionGroupAlgebra

/-! Checks of the definitions of O000705 (Dihedral groups), O000707 (Dicyclic groups), and O000708
(Generalized quaternion groups) against the defining relations and orders of the records, with
values computed by hand, and against the groups of the algebra records O000358 and O000359. -/

namespace Catalogue.Tests.DihedralAndDicyclicGroups

open Catalogue DihedralGroup QuaternionGroup

/-- The dihedral group `D_5` has ten elements. -/
example : Fintype.card (DihedralGroups 5) = 10 := by decide

/-- In `D_5` the rotation `r` has order five, the reflection `s` has order two, and `s r s⁻¹ = r⁻¹`. -/
example : (r 1 : DihedralGroups 5) ^ 5 = 1 ∧ (r 1 : DihedralGroups 5) ≠ 1 ∧
    (sr 0 : DihedralGroups 5) * sr 0 = 1 ∧ (sr 0 : DihedralGroups 5) * r 1 * (sr 0)⁻¹ = r (-1) := by
  decide

/-- The dihedral group `D_3` has exactly three elements of order two, its reflections. -/
example : (Finset.univ.filter fun g : DihedralGroups 3 => g ≠ 1 ∧ g ^ 2 = 1).card = 3 := by decide

/-- The dihedral group algebra of O000358 is the group algebra of `D_N`. -/
example : DihedralGroupAlgebras 5 ℤ = MonoidAlgebra ℤ (DihedralGroups 5) := rfl

/-- The dicyclic group `Dic_3` has twelve elements. -/
example : Fintype.card (DicyclicGroups 3) = 12 := by decide

/-- In `Dic_3` the element `a` has order six, `x^2 = a^3`, and `x a x⁻¹ = a⁻¹`. -/
example : (a 1 : DicyclicGroups 3) ^ 6 = 1 ∧ (a 1 : DicyclicGroups 3) ^ 3 ≠ 1 ∧
    (xa 0 : DicyclicGroups 3) ^ 2 = a 1 ^ 3 ∧ (xa 0 : DicyclicGroups 3) * a 1 * (xa 0)⁻¹ = (a 1)⁻¹ := by
  decide

/-- The group algebra of O000359 is the group algebra of `Dic_2 = Q_8`. -/
example : QuaternionGroupAlgebra ℤ = MonoidAlgebra ℤ (DicyclicGroups 2) := rfl

/-- The generalized quaternion group `Q_16` has sixteen elements and a unique element of order two. -/
example : Fintype.card (GeneralizedQuaternionGroups 4) = 16 ∧
    (Finset.univ.filter fun g : GeneralizedQuaternionGroups 4 => g ≠ 1 ∧ g ^ 2 = 1).card = 1 := by
  decide

end Catalogue.Tests.DihedralAndDicyclicGroups
