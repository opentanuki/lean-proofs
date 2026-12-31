import Catalogue.Properties.ChevalleyGroupsF4Tables

/-! The tables of the root elements 12 to 23 of type $F_4$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsF4Ok1

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsF4Tables

/-- The table of the root element 12 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok F4.data.dim (codesOf F4.data.codes 12) 12
    (tabs.getD 12 .leaf) = true := by decide +kernel

/-- The table of the root element 13 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok F4.data.dim (codesOf F4.data.codes 13) 13
    (tabs.getD 13 .leaf) = true := by decide +kernel

/-- The table of the root element 14 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok F4.data.dim (codesOf F4.data.codes 14) 14
    (tabs.getD 14 .leaf) = true := by decide +kernel

/-- The table of the root element 15 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok F4.data.dim (codesOf F4.data.codes 15) 15
    (tabs.getD 15 .leaf) = true := by decide +kernel

/-- The table of the root element 16 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok F4.data.dim (codesOf F4.data.codes 16) 16
    (tabs.getD 16 .leaf) = true := by decide +kernel

/-- The table of the root element 17 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok F4.data.dim (codesOf F4.data.codes 17) 17
    (tabs.getD 17 .leaf) = true := by decide +kernel

/-- The table of the root element 18 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok F4.data.dim (codesOf F4.data.codes 18) 18
    (tabs.getD 18 .leaf) = true := by decide +kernel

/-- The table of the root element 19 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok F4.data.dim (codesOf F4.data.codes 19) 19
    (tabs.getD 19 .leaf) = true := by decide +kernel

/-- The table of the root element 20 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok F4.data.dim (codesOf F4.data.codes 20) 20
    (tabs.getD 20 .leaf) = true := by decide +kernel

/-- The table of the root element 21 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok F4.data.dim (codesOf F4.data.codes 21) 21
    (tabs.getD 21 .leaf) = true := by decide +kernel

/-- The table of the root element 22 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok F4.data.dim (codesOf F4.data.codes 22) 22
    (tabs.getD 22 .leaf) = true := by decide +kernel

/-- The table of the root element 23 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok F4.data.dim (codesOf F4.data.codes 23) 23
    (tabs.getD 23 .leaf) = true := by decide +kernel

/-- The tables of the root elements 12 to 23 agree with the structure constants. -/
theorem ok : ∀ i < 12, ColTree.ok F4.data.dim (codesOf F4.data.codes (12 * 1 + i))
    (12 * 1 + i) (tabs.getD (12 * 1 + i) .leaf) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact ok_0
  | 1, _ => exact ok_1
  | 2, _ => exact ok_2
  | 3, _ => exact ok_3
  | 4, _ => exact ok_4
  | 5, _ => exact ok_5
  | 6, _ => exact ok_6
  | 7, _ => exact ok_7
  | 8, _ => exact ok_8
  | 9, _ => exact ok_9
  | 10, _ => exact ok_10
  | 11, _ => exact ok_11
  | i + 12, hi => exact absurd hi (by omega)

end Catalogue.Properties.ChevalleyGroupsF4Ok1
