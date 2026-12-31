import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The tables of the root elements 120 to 139 of type $E_8$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Ok6

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The table of the root element 120 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E8.data.dim (codesOf E8.data.codes 120) 120
    (tabs.getD 120 .leaf) = true := by decide +kernel

/-- The table of the root element 121 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E8.data.dim (codesOf E8.data.codes 121) 121
    (tabs.getD 121 .leaf) = true := by decide +kernel

/-- The table of the root element 122 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E8.data.dim (codesOf E8.data.codes 122) 122
    (tabs.getD 122 .leaf) = true := by decide +kernel

/-- The table of the root element 123 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E8.data.dim (codesOf E8.data.codes 123) 123
    (tabs.getD 123 .leaf) = true := by decide +kernel

/-- The table of the root element 124 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E8.data.dim (codesOf E8.data.codes 124) 124
    (tabs.getD 124 .leaf) = true := by decide +kernel

/-- The table of the root element 125 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E8.data.dim (codesOf E8.data.codes 125) 125
    (tabs.getD 125 .leaf) = true := by decide +kernel

/-- The table of the root element 126 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E8.data.dim (codesOf E8.data.codes 126) 126
    (tabs.getD 126 .leaf) = true := by decide +kernel

/-- The table of the root element 127 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E8.data.dim (codesOf E8.data.codes 127) 127
    (tabs.getD 127 .leaf) = true := by decide +kernel

/-- The table of the root element 128 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E8.data.dim (codesOf E8.data.codes 128) 128
    (tabs.getD 128 .leaf) = true := by decide +kernel

/-- The table of the root element 129 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E8.data.dim (codesOf E8.data.codes 129) 129
    (tabs.getD 129 .leaf) = true := by decide +kernel

/-- The table of the root element 130 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E8.data.dim (codesOf E8.data.codes 130) 130
    (tabs.getD 130 .leaf) = true := by decide +kernel

/-- The table of the root element 131 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E8.data.dim (codesOf E8.data.codes 131) 131
    (tabs.getD 131 .leaf) = true := by decide +kernel

/-- The table of the root element 132 agrees with the structure constants. -/
theorem ok_12 : ColTree.ok E8.data.dim (codesOf E8.data.codes 132) 132
    (tabs.getD 132 .leaf) = true := by decide +kernel

/-- The table of the root element 133 agrees with the structure constants. -/
theorem ok_13 : ColTree.ok E8.data.dim (codesOf E8.data.codes 133) 133
    (tabs.getD 133 .leaf) = true := by decide +kernel

/-- The table of the root element 134 agrees with the structure constants. -/
theorem ok_14 : ColTree.ok E8.data.dim (codesOf E8.data.codes 134) 134
    (tabs.getD 134 .leaf) = true := by decide +kernel

/-- The table of the root element 135 agrees with the structure constants. -/
theorem ok_15 : ColTree.ok E8.data.dim (codesOf E8.data.codes 135) 135
    (tabs.getD 135 .leaf) = true := by decide +kernel

/-- The table of the root element 136 agrees with the structure constants. -/
theorem ok_16 : ColTree.ok E8.data.dim (codesOf E8.data.codes 136) 136
    (tabs.getD 136 .leaf) = true := by decide +kernel

/-- The table of the root element 137 agrees with the structure constants. -/
theorem ok_17 : ColTree.ok E8.data.dim (codesOf E8.data.codes 137) 137
    (tabs.getD 137 .leaf) = true := by decide +kernel

/-- The table of the root element 138 agrees with the structure constants. -/
theorem ok_18 : ColTree.ok E8.data.dim (codesOf E8.data.codes 138) 138
    (tabs.getD 138 .leaf) = true := by decide +kernel

/-- The table of the root element 139 agrees with the structure constants. -/
theorem ok_19 : ColTree.ok E8.data.dim (codesOf E8.data.codes 139) 139
    (tabs.getD 139 .leaf) = true := by decide +kernel

/-- The tables of the root elements 120 to 139 agree with the structure constants. -/
theorem ok : ∀ i < 20, ColTree.ok E8.data.dim (codesOf E8.data.codes (20 * 6 + i))
    (20 * 6 + i) (tabs.getD (20 * 6 + i) .leaf) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Ok6
