import Catalogue.Properties.ChevalleyGroupsE7Tables

/-! The tables of the root elements 90 to 107 of type $E_7$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE7Ok5

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE7Tables

/-- The table of the root element 90 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E7.data.dim (codesOf E7.data.codes 90) 90
    (tabs.getD 90 .leaf) = true := by decide +kernel

/-- The table of the root element 91 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E7.data.dim (codesOf E7.data.codes 91) 91
    (tabs.getD 91 .leaf) = true := by decide +kernel

/-- The table of the root element 92 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E7.data.dim (codesOf E7.data.codes 92) 92
    (tabs.getD 92 .leaf) = true := by decide +kernel

/-- The table of the root element 93 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E7.data.dim (codesOf E7.data.codes 93) 93
    (tabs.getD 93 .leaf) = true := by decide +kernel

/-- The table of the root element 94 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E7.data.dim (codesOf E7.data.codes 94) 94
    (tabs.getD 94 .leaf) = true := by decide +kernel

/-- The table of the root element 95 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E7.data.dim (codesOf E7.data.codes 95) 95
    (tabs.getD 95 .leaf) = true := by decide +kernel

/-- The table of the root element 96 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E7.data.dim (codesOf E7.data.codes 96) 96
    (tabs.getD 96 .leaf) = true := by decide +kernel

/-- The table of the root element 97 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E7.data.dim (codesOf E7.data.codes 97) 97
    (tabs.getD 97 .leaf) = true := by decide +kernel

/-- The table of the root element 98 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E7.data.dim (codesOf E7.data.codes 98) 98
    (tabs.getD 98 .leaf) = true := by decide +kernel

/-- The table of the root element 99 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E7.data.dim (codesOf E7.data.codes 99) 99
    (tabs.getD 99 .leaf) = true := by decide +kernel

/-- The table of the root element 100 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E7.data.dim (codesOf E7.data.codes 100) 100
    (tabs.getD 100 .leaf) = true := by decide +kernel

/-- The table of the root element 101 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E7.data.dim (codesOf E7.data.codes 101) 101
    (tabs.getD 101 .leaf) = true := by decide +kernel

/-- The table of the root element 102 agrees with the structure constants. -/
theorem ok_12 : ColTree.ok E7.data.dim (codesOf E7.data.codes 102) 102
    (tabs.getD 102 .leaf) = true := by decide +kernel

/-- The table of the root element 103 agrees with the structure constants. -/
theorem ok_13 : ColTree.ok E7.data.dim (codesOf E7.data.codes 103) 103
    (tabs.getD 103 .leaf) = true := by decide +kernel

/-- The table of the root element 104 agrees with the structure constants. -/
theorem ok_14 : ColTree.ok E7.data.dim (codesOf E7.data.codes 104) 104
    (tabs.getD 104 .leaf) = true := by decide +kernel

/-- The table of the root element 105 agrees with the structure constants. -/
theorem ok_15 : ColTree.ok E7.data.dim (codesOf E7.data.codes 105) 105
    (tabs.getD 105 .leaf) = true := by decide +kernel

/-- The table of the root element 106 agrees with the structure constants. -/
theorem ok_16 : ColTree.ok E7.data.dim (codesOf E7.data.codes 106) 106
    (tabs.getD 106 .leaf) = true := by decide +kernel

/-- The table of the root element 107 agrees with the structure constants. -/
theorem ok_17 : ColTree.ok E7.data.dim (codesOf E7.data.codes 107) 107
    (tabs.getD 107 .leaf) = true := by decide +kernel

/-- The tables of the root elements 90 to 107 agree with the structure constants. -/
theorem ok : ∀ i < 18, ColTree.ok E7.data.dim (codesOf E7.data.codes (18 * 5 + i))
    (18 * 5 + i) (tabs.getD (18 * 5 + i) .leaf) = true := by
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
  | i + 18, hi => exact absurd hi (by omega)

end Catalogue.Properties.ChevalleyGroupsE7Ok5
