import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The tables of the root elements 80 to 99 of type $E_8$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Ok4

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The table of the root element 80 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E8.data.dim (codesOf E8.data.codes 80) 80
    (tabs.getD 80 .leaf) = true := by decide +kernel

/-- The table of the root element 81 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E8.data.dim (codesOf E8.data.codes 81) 81
    (tabs.getD 81 .leaf) = true := by decide +kernel

/-- The table of the root element 82 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E8.data.dim (codesOf E8.data.codes 82) 82
    (tabs.getD 82 .leaf) = true := by decide +kernel

/-- The table of the root element 83 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E8.data.dim (codesOf E8.data.codes 83) 83
    (tabs.getD 83 .leaf) = true := by decide +kernel

/-- The table of the root element 84 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E8.data.dim (codesOf E8.data.codes 84) 84
    (tabs.getD 84 .leaf) = true := by decide +kernel

/-- The table of the root element 85 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E8.data.dim (codesOf E8.data.codes 85) 85
    (tabs.getD 85 .leaf) = true := by decide +kernel

/-- The table of the root element 86 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E8.data.dim (codesOf E8.data.codes 86) 86
    (tabs.getD 86 .leaf) = true := by decide +kernel

/-- The table of the root element 87 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E8.data.dim (codesOf E8.data.codes 87) 87
    (tabs.getD 87 .leaf) = true := by decide +kernel

/-- The table of the root element 88 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E8.data.dim (codesOf E8.data.codes 88) 88
    (tabs.getD 88 .leaf) = true := by decide +kernel

/-- The table of the root element 89 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E8.data.dim (codesOf E8.data.codes 89) 89
    (tabs.getD 89 .leaf) = true := by decide +kernel

/-- The table of the root element 90 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E8.data.dim (codesOf E8.data.codes 90) 90
    (tabs.getD 90 .leaf) = true := by decide +kernel

/-- The table of the root element 91 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E8.data.dim (codesOf E8.data.codes 91) 91
    (tabs.getD 91 .leaf) = true := by decide +kernel

/-- The table of the root element 92 agrees with the structure constants. -/
theorem ok_12 : ColTree.ok E8.data.dim (codesOf E8.data.codes 92) 92
    (tabs.getD 92 .leaf) = true := by decide +kernel

/-- The table of the root element 93 agrees with the structure constants. -/
theorem ok_13 : ColTree.ok E8.data.dim (codesOf E8.data.codes 93) 93
    (tabs.getD 93 .leaf) = true := by decide +kernel

/-- The table of the root element 94 agrees with the structure constants. -/
theorem ok_14 : ColTree.ok E8.data.dim (codesOf E8.data.codes 94) 94
    (tabs.getD 94 .leaf) = true := by decide +kernel

/-- The table of the root element 95 agrees with the structure constants. -/
theorem ok_15 : ColTree.ok E8.data.dim (codesOf E8.data.codes 95) 95
    (tabs.getD 95 .leaf) = true := by decide +kernel

/-- The table of the root element 96 agrees with the structure constants. -/
theorem ok_16 : ColTree.ok E8.data.dim (codesOf E8.data.codes 96) 96
    (tabs.getD 96 .leaf) = true := by decide +kernel

/-- The table of the root element 97 agrees with the structure constants. -/
theorem ok_17 : ColTree.ok E8.data.dim (codesOf E8.data.codes 97) 97
    (tabs.getD 97 .leaf) = true := by decide +kernel

/-- The table of the root element 98 agrees with the structure constants. -/
theorem ok_18 : ColTree.ok E8.data.dim (codesOf E8.data.codes 98) 98
    (tabs.getD 98 .leaf) = true := by decide +kernel

/-- The table of the root element 99 agrees with the structure constants. -/
theorem ok_19 : ColTree.ok E8.data.dim (codesOf E8.data.codes 99) 99
    (tabs.getD 99 .leaf) = true := by decide +kernel

/-- The tables of the root elements 80 to 99 agree with the structure constants. -/
theorem ok : ∀ i < 20, ColTree.ok E8.data.dim (codesOf E8.data.codes (20 * 4 + i))
    (20 * 4 + i) (tabs.getD (20 * 4 + i) .leaf) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Ok4
