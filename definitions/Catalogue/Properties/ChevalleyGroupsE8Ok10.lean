import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The tables of the root elements 200 to 219 of type $E_8$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Ok10

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The table of the root element 200 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E8.data.dim (codesOf E8.data.codes 200) 200
    (tabs.getD 200 .leaf) = true := by decide +kernel

/-- The table of the root element 201 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E8.data.dim (codesOf E8.data.codes 201) 201
    (tabs.getD 201 .leaf) = true := by decide +kernel

/-- The table of the root element 202 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E8.data.dim (codesOf E8.data.codes 202) 202
    (tabs.getD 202 .leaf) = true := by decide +kernel

/-- The table of the root element 203 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E8.data.dim (codesOf E8.data.codes 203) 203
    (tabs.getD 203 .leaf) = true := by decide +kernel

/-- The table of the root element 204 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E8.data.dim (codesOf E8.data.codes 204) 204
    (tabs.getD 204 .leaf) = true := by decide +kernel

/-- The table of the root element 205 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E8.data.dim (codesOf E8.data.codes 205) 205
    (tabs.getD 205 .leaf) = true := by decide +kernel

/-- The table of the root element 206 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E8.data.dim (codesOf E8.data.codes 206) 206
    (tabs.getD 206 .leaf) = true := by decide +kernel

/-- The table of the root element 207 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E8.data.dim (codesOf E8.data.codes 207) 207
    (tabs.getD 207 .leaf) = true := by decide +kernel

/-- The table of the root element 208 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E8.data.dim (codesOf E8.data.codes 208) 208
    (tabs.getD 208 .leaf) = true := by decide +kernel

/-- The table of the root element 209 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E8.data.dim (codesOf E8.data.codes 209) 209
    (tabs.getD 209 .leaf) = true := by decide +kernel

/-- The table of the root element 210 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E8.data.dim (codesOf E8.data.codes 210) 210
    (tabs.getD 210 .leaf) = true := by decide +kernel

/-- The table of the root element 211 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E8.data.dim (codesOf E8.data.codes 211) 211
    (tabs.getD 211 .leaf) = true := by decide +kernel

/-- The table of the root element 212 agrees with the structure constants. -/
theorem ok_12 : ColTree.ok E8.data.dim (codesOf E8.data.codes 212) 212
    (tabs.getD 212 .leaf) = true := by decide +kernel

/-- The table of the root element 213 agrees with the structure constants. -/
theorem ok_13 : ColTree.ok E8.data.dim (codesOf E8.data.codes 213) 213
    (tabs.getD 213 .leaf) = true := by decide +kernel

/-- The table of the root element 214 agrees with the structure constants. -/
theorem ok_14 : ColTree.ok E8.data.dim (codesOf E8.data.codes 214) 214
    (tabs.getD 214 .leaf) = true := by decide +kernel

/-- The table of the root element 215 agrees with the structure constants. -/
theorem ok_15 : ColTree.ok E8.data.dim (codesOf E8.data.codes 215) 215
    (tabs.getD 215 .leaf) = true := by decide +kernel

/-- The table of the root element 216 agrees with the structure constants. -/
theorem ok_16 : ColTree.ok E8.data.dim (codesOf E8.data.codes 216) 216
    (tabs.getD 216 .leaf) = true := by decide +kernel

/-- The table of the root element 217 agrees with the structure constants. -/
theorem ok_17 : ColTree.ok E8.data.dim (codesOf E8.data.codes 217) 217
    (tabs.getD 217 .leaf) = true := by decide +kernel

/-- The table of the root element 218 agrees with the structure constants. -/
theorem ok_18 : ColTree.ok E8.data.dim (codesOf E8.data.codes 218) 218
    (tabs.getD 218 .leaf) = true := by decide +kernel

/-- The table of the root element 219 agrees with the structure constants. -/
theorem ok_19 : ColTree.ok E8.data.dim (codesOf E8.data.codes 219) 219
    (tabs.getD 219 .leaf) = true := by decide +kernel

/-- The tables of the root elements 200 to 219 agree with the structure constants. -/
theorem ok : ∀ i < 20, ColTree.ok E8.data.dim (codesOf E8.data.codes (20 * 10 + i))
    (20 * 10 + i) (tabs.getD (20 * 10 + i) .leaf) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Ok10
