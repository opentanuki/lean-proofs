import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The tables of the root elements 100 to 119 of type $E_8$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Ok5

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The table of the root element 100 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E8.data.dim (codesOf E8.data.codes 100) 100
    (tabs.getD 100 .leaf) = true := by decide +kernel

/-- The table of the root element 101 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E8.data.dim (codesOf E8.data.codes 101) 101
    (tabs.getD 101 .leaf) = true := by decide +kernel

/-- The table of the root element 102 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E8.data.dim (codesOf E8.data.codes 102) 102
    (tabs.getD 102 .leaf) = true := by decide +kernel

/-- The table of the root element 103 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E8.data.dim (codesOf E8.data.codes 103) 103
    (tabs.getD 103 .leaf) = true := by decide +kernel

/-- The table of the root element 104 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E8.data.dim (codesOf E8.data.codes 104) 104
    (tabs.getD 104 .leaf) = true := by decide +kernel

/-- The table of the root element 105 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E8.data.dim (codesOf E8.data.codes 105) 105
    (tabs.getD 105 .leaf) = true := by decide +kernel

/-- The table of the root element 106 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E8.data.dim (codesOf E8.data.codes 106) 106
    (tabs.getD 106 .leaf) = true := by decide +kernel

/-- The table of the root element 107 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E8.data.dim (codesOf E8.data.codes 107) 107
    (tabs.getD 107 .leaf) = true := by decide +kernel

/-- The table of the root element 108 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E8.data.dim (codesOf E8.data.codes 108) 108
    (tabs.getD 108 .leaf) = true := by decide +kernel

/-- The table of the root element 109 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E8.data.dim (codesOf E8.data.codes 109) 109
    (tabs.getD 109 .leaf) = true := by decide +kernel

/-- The table of the root element 110 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E8.data.dim (codesOf E8.data.codes 110) 110
    (tabs.getD 110 .leaf) = true := by decide +kernel

/-- The table of the root element 111 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E8.data.dim (codesOf E8.data.codes 111) 111
    (tabs.getD 111 .leaf) = true := by decide +kernel

/-- The table of the root element 112 agrees with the structure constants. -/
theorem ok_12 : ColTree.ok E8.data.dim (codesOf E8.data.codes 112) 112
    (tabs.getD 112 .leaf) = true := by decide +kernel

/-- The table of the root element 113 agrees with the structure constants. -/
theorem ok_13 : ColTree.ok E8.data.dim (codesOf E8.data.codes 113) 113
    (tabs.getD 113 .leaf) = true := by decide +kernel

/-- The table of the root element 114 agrees with the structure constants. -/
theorem ok_14 : ColTree.ok E8.data.dim (codesOf E8.data.codes 114) 114
    (tabs.getD 114 .leaf) = true := by decide +kernel

/-- The table of the root element 115 agrees with the structure constants. -/
theorem ok_15 : ColTree.ok E8.data.dim (codesOf E8.data.codes 115) 115
    (tabs.getD 115 .leaf) = true := by decide +kernel

/-- The table of the root element 116 agrees with the structure constants. -/
theorem ok_16 : ColTree.ok E8.data.dim (codesOf E8.data.codes 116) 116
    (tabs.getD 116 .leaf) = true := by decide +kernel

/-- The table of the root element 117 agrees with the structure constants. -/
theorem ok_17 : ColTree.ok E8.data.dim (codesOf E8.data.codes 117) 117
    (tabs.getD 117 .leaf) = true := by decide +kernel

/-- The table of the root element 118 agrees with the structure constants. -/
theorem ok_18 : ColTree.ok E8.data.dim (codesOf E8.data.codes 118) 118
    (tabs.getD 118 .leaf) = true := by decide +kernel

/-- The table of the root element 119 agrees with the structure constants. -/
theorem ok_19 : ColTree.ok E8.data.dim (codesOf E8.data.codes 119) 119
    (tabs.getD 119 .leaf) = true := by decide +kernel

/-- The tables of the root elements 100 to 119 agree with the structure constants. -/
theorem ok : ∀ i < 20, ColTree.ok E8.data.dim (codesOf E8.data.codes (20 * 5 + i))
    (20 * 5 + i) (tabs.getD (20 * 5 + i) .leaf) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Ok5
