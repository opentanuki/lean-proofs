import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The tables of the root elements 0 to 19 of type $E_8$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Ok0

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The table of the root element 0 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E8.data.dim (codesOf E8.data.codes 0) 0
    (tabs.getD 0 .leaf) = true := by decide +kernel

/-- The table of the root element 1 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E8.data.dim (codesOf E8.data.codes 1) 1
    (tabs.getD 1 .leaf) = true := by decide +kernel

/-- The table of the root element 2 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E8.data.dim (codesOf E8.data.codes 2) 2
    (tabs.getD 2 .leaf) = true := by decide +kernel

/-- The table of the root element 3 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E8.data.dim (codesOf E8.data.codes 3) 3
    (tabs.getD 3 .leaf) = true := by decide +kernel

/-- The table of the root element 4 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E8.data.dim (codesOf E8.data.codes 4) 4
    (tabs.getD 4 .leaf) = true := by decide +kernel

/-- The table of the root element 5 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E8.data.dim (codesOf E8.data.codes 5) 5
    (tabs.getD 5 .leaf) = true := by decide +kernel

/-- The table of the root element 6 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E8.data.dim (codesOf E8.data.codes 6) 6
    (tabs.getD 6 .leaf) = true := by decide +kernel

/-- The table of the root element 7 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E8.data.dim (codesOf E8.data.codes 7) 7
    (tabs.getD 7 .leaf) = true := by decide +kernel

/-- The table of the root element 8 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E8.data.dim (codesOf E8.data.codes 8) 8
    (tabs.getD 8 .leaf) = true := by decide +kernel

/-- The table of the root element 9 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E8.data.dim (codesOf E8.data.codes 9) 9
    (tabs.getD 9 .leaf) = true := by decide +kernel

/-- The table of the root element 10 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E8.data.dim (codesOf E8.data.codes 10) 10
    (tabs.getD 10 .leaf) = true := by decide +kernel

/-- The table of the root element 11 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E8.data.dim (codesOf E8.data.codes 11) 11
    (tabs.getD 11 .leaf) = true := by decide +kernel

/-- The table of the root element 12 agrees with the structure constants. -/
theorem ok_12 : ColTree.ok E8.data.dim (codesOf E8.data.codes 12) 12
    (tabs.getD 12 .leaf) = true := by decide +kernel

/-- The table of the root element 13 agrees with the structure constants. -/
theorem ok_13 : ColTree.ok E8.data.dim (codesOf E8.data.codes 13) 13
    (tabs.getD 13 .leaf) = true := by decide +kernel

/-- The table of the root element 14 agrees with the structure constants. -/
theorem ok_14 : ColTree.ok E8.data.dim (codesOf E8.data.codes 14) 14
    (tabs.getD 14 .leaf) = true := by decide +kernel

/-- The table of the root element 15 agrees with the structure constants. -/
theorem ok_15 : ColTree.ok E8.data.dim (codesOf E8.data.codes 15) 15
    (tabs.getD 15 .leaf) = true := by decide +kernel

/-- The table of the root element 16 agrees with the structure constants. -/
theorem ok_16 : ColTree.ok E8.data.dim (codesOf E8.data.codes 16) 16
    (tabs.getD 16 .leaf) = true := by decide +kernel

/-- The table of the root element 17 agrees with the structure constants. -/
theorem ok_17 : ColTree.ok E8.data.dim (codesOf E8.data.codes 17) 17
    (tabs.getD 17 .leaf) = true := by decide +kernel

/-- The table of the root element 18 agrees with the structure constants. -/
theorem ok_18 : ColTree.ok E8.data.dim (codesOf E8.data.codes 18) 18
    (tabs.getD 18 .leaf) = true := by decide +kernel

/-- The table of the root element 19 agrees with the structure constants. -/
theorem ok_19 : ColTree.ok E8.data.dim (codesOf E8.data.codes 19) 19
    (tabs.getD 19 .leaf) = true := by decide +kernel

/-- The tables of the root elements 0 to 19 agree with the structure constants. -/
theorem ok : ∀ i < 20, ColTree.ok E8.data.dim (codesOf E8.data.codes (20 * 0 + i))
    (20 * 0 + i) (tabs.getD (20 * 0 + i) .leaf) = true := by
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
  | 12, _ => exact ok_12
  | 13, _ => exact ok_13
  | 14, _ => exact ok_14
  | 15, _ => exact ok_15
  | 16, _ => exact ok_16
  | 17, _ => exact ok_17
  | 18, _ => exact ok_18
  | 19, _ => exact ok_19
  | i + 20, hi => exact absurd hi (by omega)

end Catalogue.Properties.ChevalleyGroupsE8Ok0
