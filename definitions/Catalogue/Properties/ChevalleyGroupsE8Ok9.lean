import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The tables of the root elements 180 to 199 of type $E_8$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Ok9

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The table of the root element 180 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E8.data.dim (codesOf E8.data.codes 180) 180
    (tabs.getD 180 .leaf) = true := by decide +kernel

/-- The table of the root element 181 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E8.data.dim (codesOf E8.data.codes 181) 181
    (tabs.getD 181 .leaf) = true := by decide +kernel

/-- The table of the root element 182 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E8.data.dim (codesOf E8.data.codes 182) 182
    (tabs.getD 182 .leaf) = true := by decide +kernel

/-- The table of the root element 183 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E8.data.dim (codesOf E8.data.codes 183) 183
    (tabs.getD 183 .leaf) = true := by decide +kernel

/-- The table of the root element 184 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E8.data.dim (codesOf E8.data.codes 184) 184
    (tabs.getD 184 .leaf) = true := by decide +kernel

/-- The table of the root element 185 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E8.data.dim (codesOf E8.data.codes 185) 185
    (tabs.getD 185 .leaf) = true := by decide +kernel

/-- The table of the root element 186 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E8.data.dim (codesOf E8.data.codes 186) 186
    (tabs.getD 186 .leaf) = true := by decide +kernel

/-- The table of the root element 187 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E8.data.dim (codesOf E8.data.codes 187) 187
    (tabs.getD 187 .leaf) = true := by decide +kernel

/-- The table of the root element 188 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E8.data.dim (codesOf E8.data.codes 188) 188
    (tabs.getD 188 .leaf) = true := by decide +kernel

/-- The table of the root element 189 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E8.data.dim (codesOf E8.data.codes 189) 189
    (tabs.getD 189 .leaf) = true := by decide +kernel

/-- The table of the root element 190 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E8.data.dim (codesOf E8.data.codes 190) 190
    (tabs.getD 190 .leaf) = true := by decide +kernel

/-- The table of the root element 191 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E8.data.dim (codesOf E8.data.codes 191) 191
    (tabs.getD 191 .leaf) = true := by decide +kernel

/-- The table of the root element 192 agrees with the structure constants. -/
theorem ok_12 : ColTree.ok E8.data.dim (codesOf E8.data.codes 192) 192
    (tabs.getD 192 .leaf) = true := by decide +kernel

/-- The table of the root element 193 agrees with the structure constants. -/
theorem ok_13 : ColTree.ok E8.data.dim (codesOf E8.data.codes 193) 193
    (tabs.getD 193 .leaf) = true := by decide +kernel

/-- The table of the root element 194 agrees with the structure constants. -/
theorem ok_14 : ColTree.ok E8.data.dim (codesOf E8.data.codes 194) 194
    (tabs.getD 194 .leaf) = true := by decide +kernel

/-- The table of the root element 195 agrees with the structure constants. -/
theorem ok_15 : ColTree.ok E8.data.dim (codesOf E8.data.codes 195) 195
    (tabs.getD 195 .leaf) = true := by decide +kernel

/-- The table of the root element 196 agrees with the structure constants. -/
theorem ok_16 : ColTree.ok E8.data.dim (codesOf E8.data.codes 196) 196
    (tabs.getD 196 .leaf) = true := by decide +kernel

/-- The table of the root element 197 agrees with the structure constants. -/
theorem ok_17 : ColTree.ok E8.data.dim (codesOf E8.data.codes 197) 197
    (tabs.getD 197 .leaf) = true := by decide +kernel

/-- The table of the root element 198 agrees with the structure constants. -/
theorem ok_18 : ColTree.ok E8.data.dim (codesOf E8.data.codes 198) 198
    (tabs.getD 198 .leaf) = true := by decide +kernel

/-- The table of the root element 199 agrees with the structure constants. -/
theorem ok_19 : ColTree.ok E8.data.dim (codesOf E8.data.codes 199) 199
    (tabs.getD 199 .leaf) = true := by decide +kernel

/-- The tables of the root elements 180 to 199 agree with the structure constants. -/
theorem ok : ∀ i < 20, ColTree.ok E8.data.dim (codesOf E8.data.codes (20 * 9 + i))
    (20 * 9 + i) (tabs.getD (20 * 9 + i) .leaf) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Ok9
