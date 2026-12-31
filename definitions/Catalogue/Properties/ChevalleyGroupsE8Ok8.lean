import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The tables of the root elements 160 to 179 of type $E_8$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Ok8

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The table of the root element 160 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E8.data.dim (codesOf E8.data.codes 160) 160
    (tabs.getD 160 .leaf) = true := by decide +kernel

/-- The table of the root element 161 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E8.data.dim (codesOf E8.data.codes 161) 161
    (tabs.getD 161 .leaf) = true := by decide +kernel

/-- The table of the root element 162 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E8.data.dim (codesOf E8.data.codes 162) 162
    (tabs.getD 162 .leaf) = true := by decide +kernel

/-- The table of the root element 163 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E8.data.dim (codesOf E8.data.codes 163) 163
    (tabs.getD 163 .leaf) = true := by decide +kernel

/-- The table of the root element 164 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E8.data.dim (codesOf E8.data.codes 164) 164
    (tabs.getD 164 .leaf) = true := by decide +kernel

/-- The table of the root element 165 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E8.data.dim (codesOf E8.data.codes 165) 165
    (tabs.getD 165 .leaf) = true := by decide +kernel

/-- The table of the root element 166 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E8.data.dim (codesOf E8.data.codes 166) 166
    (tabs.getD 166 .leaf) = true := by decide +kernel

/-- The table of the root element 167 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E8.data.dim (codesOf E8.data.codes 167) 167
    (tabs.getD 167 .leaf) = true := by decide +kernel

/-- The table of the root element 168 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E8.data.dim (codesOf E8.data.codes 168) 168
    (tabs.getD 168 .leaf) = true := by decide +kernel

/-- The table of the root element 169 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E8.data.dim (codesOf E8.data.codes 169) 169
    (tabs.getD 169 .leaf) = true := by decide +kernel

/-- The table of the root element 170 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E8.data.dim (codesOf E8.data.codes 170) 170
    (tabs.getD 170 .leaf) = true := by decide +kernel

/-- The table of the root element 171 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E8.data.dim (codesOf E8.data.codes 171) 171
    (tabs.getD 171 .leaf) = true := by decide +kernel

/-- The table of the root element 172 agrees with the structure constants. -/
theorem ok_12 : ColTree.ok E8.data.dim (codesOf E8.data.codes 172) 172
    (tabs.getD 172 .leaf) = true := by decide +kernel

/-- The table of the root element 173 agrees with the structure constants. -/
theorem ok_13 : ColTree.ok E8.data.dim (codesOf E8.data.codes 173) 173
    (tabs.getD 173 .leaf) = true := by decide +kernel

/-- The table of the root element 174 agrees with the structure constants. -/
theorem ok_14 : ColTree.ok E8.data.dim (codesOf E8.data.codes 174) 174
    (tabs.getD 174 .leaf) = true := by decide +kernel

/-- The table of the root element 175 agrees with the structure constants. -/
theorem ok_15 : ColTree.ok E8.data.dim (codesOf E8.data.codes 175) 175
    (tabs.getD 175 .leaf) = true := by decide +kernel

/-- The table of the root element 176 agrees with the structure constants. -/
theorem ok_16 : ColTree.ok E8.data.dim (codesOf E8.data.codes 176) 176
    (tabs.getD 176 .leaf) = true := by decide +kernel

/-- The table of the root element 177 agrees with the structure constants. -/
theorem ok_17 : ColTree.ok E8.data.dim (codesOf E8.data.codes 177) 177
    (tabs.getD 177 .leaf) = true := by decide +kernel

/-- The table of the root element 178 agrees with the structure constants. -/
theorem ok_18 : ColTree.ok E8.data.dim (codesOf E8.data.codes 178) 178
    (tabs.getD 178 .leaf) = true := by decide +kernel

/-- The table of the root element 179 agrees with the structure constants. -/
theorem ok_19 : ColTree.ok E8.data.dim (codesOf E8.data.codes 179) 179
    (tabs.getD 179 .leaf) = true := by decide +kernel

/-- The tables of the root elements 160 to 179 agree with the structure constants. -/
theorem ok : ∀ i < 20, ColTree.ok E8.data.dim (codesOf E8.data.codes (20 * 8 + i))
    (20 * 8 + i) (tabs.getD (20 * 8 + i) .leaf) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Ok8
