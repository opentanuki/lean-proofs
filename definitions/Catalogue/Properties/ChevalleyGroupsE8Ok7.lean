import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The tables of the root elements 140 to 159 of type $E_8$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Ok7

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The table of the root element 140 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E8.data.dim (codesOf E8.data.codes 140) 140
    (tabs.getD 140 .leaf) = true := by decide +kernel

/-- The table of the root element 141 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E8.data.dim (codesOf E8.data.codes 141) 141
    (tabs.getD 141 .leaf) = true := by decide +kernel

/-- The table of the root element 142 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E8.data.dim (codesOf E8.data.codes 142) 142
    (tabs.getD 142 .leaf) = true := by decide +kernel

/-- The table of the root element 143 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E8.data.dim (codesOf E8.data.codes 143) 143
    (tabs.getD 143 .leaf) = true := by decide +kernel

/-- The table of the root element 144 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E8.data.dim (codesOf E8.data.codes 144) 144
    (tabs.getD 144 .leaf) = true := by decide +kernel

/-- The table of the root element 145 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E8.data.dim (codesOf E8.data.codes 145) 145
    (tabs.getD 145 .leaf) = true := by decide +kernel

/-- The table of the root element 146 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E8.data.dim (codesOf E8.data.codes 146) 146
    (tabs.getD 146 .leaf) = true := by decide +kernel

/-- The table of the root element 147 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E8.data.dim (codesOf E8.data.codes 147) 147
    (tabs.getD 147 .leaf) = true := by decide +kernel

/-- The table of the root element 148 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E8.data.dim (codesOf E8.data.codes 148) 148
    (tabs.getD 148 .leaf) = true := by decide +kernel

/-- The table of the root element 149 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E8.data.dim (codesOf E8.data.codes 149) 149
    (tabs.getD 149 .leaf) = true := by decide +kernel

/-- The table of the root element 150 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E8.data.dim (codesOf E8.data.codes 150) 150
    (tabs.getD 150 .leaf) = true := by decide +kernel

/-- The table of the root element 151 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E8.data.dim (codesOf E8.data.codes 151) 151
    (tabs.getD 151 .leaf) = true := by decide +kernel

/-- The table of the root element 152 agrees with the structure constants. -/
theorem ok_12 : ColTree.ok E8.data.dim (codesOf E8.data.codes 152) 152
    (tabs.getD 152 .leaf) = true := by decide +kernel

/-- The table of the root element 153 agrees with the structure constants. -/
theorem ok_13 : ColTree.ok E8.data.dim (codesOf E8.data.codes 153) 153
    (tabs.getD 153 .leaf) = true := by decide +kernel

/-- The table of the root element 154 agrees with the structure constants. -/
theorem ok_14 : ColTree.ok E8.data.dim (codesOf E8.data.codes 154) 154
    (tabs.getD 154 .leaf) = true := by decide +kernel

/-- The table of the root element 155 agrees with the structure constants. -/
theorem ok_15 : ColTree.ok E8.data.dim (codesOf E8.data.codes 155) 155
    (tabs.getD 155 .leaf) = true := by decide +kernel

/-- The table of the root element 156 agrees with the structure constants. -/
theorem ok_16 : ColTree.ok E8.data.dim (codesOf E8.data.codes 156) 156
    (tabs.getD 156 .leaf) = true := by decide +kernel

/-- The table of the root element 157 agrees with the structure constants. -/
theorem ok_17 : ColTree.ok E8.data.dim (codesOf E8.data.codes 157) 157
    (tabs.getD 157 .leaf) = true := by decide +kernel

/-- The table of the root element 158 agrees with the structure constants. -/
theorem ok_18 : ColTree.ok E8.data.dim (codesOf E8.data.codes 158) 158
    (tabs.getD 158 .leaf) = true := by decide +kernel

/-- The table of the root element 159 agrees with the structure constants. -/
theorem ok_19 : ColTree.ok E8.data.dim (codesOf E8.data.codes 159) 159
    (tabs.getD 159 .leaf) = true := by decide +kernel

/-- The tables of the root elements 140 to 159 agree with the structure constants. -/
theorem ok : ∀ i < 20, ColTree.ok E8.data.dim (codesOf E8.data.codes (20 * 7 + i))
    (20 * 7 + i) (tabs.getD (20 * 7 + i) .leaf) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Ok7
