import Catalogue.Properties.ChevalleyGroupsF4Tables

/-! The tables of the root elements 24 to 35 of type $F_4$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsF4Ok2

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsF4Tables

/-- The table of the root element 24 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok F4.data.dim (codesOf F4.data.codes 24) 24
    (tabs.getD 24 .leaf) = true := by decide +kernel

/-- The table of the root element 25 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok F4.data.dim (codesOf F4.data.codes 25) 25
    (tabs.getD 25 .leaf) = true := by decide +kernel

/-- The table of the root element 26 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok F4.data.dim (codesOf F4.data.codes 26) 26
    (tabs.getD 26 .leaf) = true := by decide +kernel

/-- The table of the root element 27 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok F4.data.dim (codesOf F4.data.codes 27) 27
    (tabs.getD 27 .leaf) = true := by decide +kernel

/-- The table of the root element 28 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok F4.data.dim (codesOf F4.data.codes 28) 28
    (tabs.getD 28 .leaf) = true := by decide +kernel

/-- The table of the root element 29 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok F4.data.dim (codesOf F4.data.codes 29) 29
    (tabs.getD 29 .leaf) = true := by decide +kernel

/-- The table of the root element 30 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok F4.data.dim (codesOf F4.data.codes 30) 30
    (tabs.getD 30 .leaf) = true := by decide +kernel

/-- The table of the root element 31 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok F4.data.dim (codesOf F4.data.codes 31) 31
    (tabs.getD 31 .leaf) = true := by decide +kernel

/-- The table of the root element 32 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok F4.data.dim (codesOf F4.data.codes 32) 32
    (tabs.getD 32 .leaf) = true := by decide +kernel

/-- The table of the root element 33 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok F4.data.dim (codesOf F4.data.codes 33) 33
    (tabs.getD 33 .leaf) = true := by decide +kernel

/-- The table of the root element 34 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok F4.data.dim (codesOf F4.data.codes 34) 34
    (tabs.getD 34 .leaf) = true := by decide +kernel

/-- The table of the root element 35 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok F4.data.dim (codesOf F4.data.codes 35) 35
    (tabs.getD 35 .leaf) = true := by decide +kernel

/-- The tables of the root elements 24 to 35 agree with the structure constants. -/
theorem ok : ∀ i < 12, ColTree.ok F4.data.dim (codesOf F4.data.codes (12 * 2 + i))
    (12 * 2 + i) (tabs.getD (12 * 2 + i) .leaf) = true := by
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

end Catalogue.Properties.ChevalleyGroupsF4Ok2
