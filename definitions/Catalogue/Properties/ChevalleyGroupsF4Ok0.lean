import Catalogue.Properties.ChevalleyGroupsF4Tables

/-! The tables of the root elements 0 to 11 of type $F_4$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsF4Ok0

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsF4Tables

/-- The table of the root element 0 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok F4.data.dim (codesOf F4.data.codes 0) 0
    (tabs.getD 0 .leaf) = true := by decide +kernel

/-- The table of the root element 1 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok F4.data.dim (codesOf F4.data.codes 1) 1
    (tabs.getD 1 .leaf) = true := by decide +kernel

/-- The table of the root element 2 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok F4.data.dim (codesOf F4.data.codes 2) 2
    (tabs.getD 2 .leaf) = true := by decide +kernel

/-- The table of the root element 3 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok F4.data.dim (codesOf F4.data.codes 3) 3
    (tabs.getD 3 .leaf) = true := by decide +kernel

/-- The table of the root element 4 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok F4.data.dim (codesOf F4.data.codes 4) 4
    (tabs.getD 4 .leaf) = true := by decide +kernel

/-- The table of the root element 5 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok F4.data.dim (codesOf F4.data.codes 5) 5
    (tabs.getD 5 .leaf) = true := by decide +kernel

/-- The table of the root element 6 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok F4.data.dim (codesOf F4.data.codes 6) 6
    (tabs.getD 6 .leaf) = true := by decide +kernel

/-- The table of the root element 7 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok F4.data.dim (codesOf F4.data.codes 7) 7
    (tabs.getD 7 .leaf) = true := by decide +kernel

/-- The table of the root element 8 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok F4.data.dim (codesOf F4.data.codes 8) 8
    (tabs.getD 8 .leaf) = true := by decide +kernel

/-- The table of the root element 9 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok F4.data.dim (codesOf F4.data.codes 9) 9
    (tabs.getD 9 .leaf) = true := by decide +kernel

/-- The table of the root element 10 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok F4.data.dim (codesOf F4.data.codes 10) 10
    (tabs.getD 10 .leaf) = true := by decide +kernel

/-- The table of the root element 11 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok F4.data.dim (codesOf F4.data.codes 11) 11
    (tabs.getD 11 .leaf) = true := by decide +kernel

/-- The tables of the root elements 0 to 11 agree with the structure constants. -/
theorem ok : ∀ i < 12, ColTree.ok F4.data.dim (codesOf F4.data.codes (12 * 0 + i))
    (12 * 0 + i) (tabs.getD (12 * 0 + i) .leaf) = true := by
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

end Catalogue.Properties.ChevalleyGroupsF4Ok0
