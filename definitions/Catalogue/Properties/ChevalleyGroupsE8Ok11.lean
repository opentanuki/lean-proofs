import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The tables of the root elements 220 to 239 of type $E_8$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Ok11

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The table of the root element 220 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E8.data.dim (codesOf E8.data.codes 220) 220
    (tabs.getD 220 .leaf) = true := by decide +kernel

/-- The table of the root element 221 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E8.data.dim (codesOf E8.data.codes 221) 221
    (tabs.getD 221 .leaf) = true := by decide +kernel

/-- The table of the root element 222 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E8.data.dim (codesOf E8.data.codes 222) 222
    (tabs.getD 222 .leaf) = true := by decide +kernel

/-- The table of the root element 223 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E8.data.dim (codesOf E8.data.codes 223) 223
    (tabs.getD 223 .leaf) = true := by decide +kernel

/-- The table of the root element 224 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E8.data.dim (codesOf E8.data.codes 224) 224
    (tabs.getD 224 .leaf) = true := by decide +kernel

/-- The table of the root element 225 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E8.data.dim (codesOf E8.data.codes 225) 225
    (tabs.getD 225 .leaf) = true := by decide +kernel

/-- The table of the root element 226 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E8.data.dim (codesOf E8.data.codes 226) 226
    (tabs.getD 226 .leaf) = true := by decide +kernel

/-- The table of the root element 227 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E8.data.dim (codesOf E8.data.codes 227) 227
    (tabs.getD 227 .leaf) = true := by decide +kernel

/-- The table of the root element 228 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E8.data.dim (codesOf E8.data.codes 228) 228
    (tabs.getD 228 .leaf) = true := by decide +kernel

/-- The table of the root element 229 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E8.data.dim (codesOf E8.data.codes 229) 229
    (tabs.getD 229 .leaf) = true := by decide +kernel

/-- The table of the root element 230 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E8.data.dim (codesOf E8.data.codes 230) 230
    (tabs.getD 230 .leaf) = true := by decide +kernel

/-- The table of the root element 231 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E8.data.dim (codesOf E8.data.codes 231) 231
    (tabs.getD 231 .leaf) = true := by decide +kernel

/-- The table of the root element 232 agrees with the structure constants. -/
theorem ok_12 : ColTree.ok E8.data.dim (codesOf E8.data.codes 232) 232
    (tabs.getD 232 .leaf) = true := by decide +kernel

/-- The table of the root element 233 agrees with the structure constants. -/
theorem ok_13 : ColTree.ok E8.data.dim (codesOf E8.data.codes 233) 233
    (tabs.getD 233 .leaf) = true := by decide +kernel

/-- The table of the root element 234 agrees with the structure constants. -/
theorem ok_14 : ColTree.ok E8.data.dim (codesOf E8.data.codes 234) 234
    (tabs.getD 234 .leaf) = true := by decide +kernel

/-- The table of the root element 235 agrees with the structure constants. -/
theorem ok_15 : ColTree.ok E8.data.dim (codesOf E8.data.codes 235) 235
    (tabs.getD 235 .leaf) = true := by decide +kernel

/-- The table of the root element 236 agrees with the structure constants. -/
theorem ok_16 : ColTree.ok E8.data.dim (codesOf E8.data.codes 236) 236
    (tabs.getD 236 .leaf) = true := by decide +kernel

/-- The table of the root element 237 agrees with the structure constants. -/
theorem ok_17 : ColTree.ok E8.data.dim (codesOf E8.data.codes 237) 237
    (tabs.getD 237 .leaf) = true := by decide +kernel

/-- The table of the root element 238 agrees with the structure constants. -/
theorem ok_18 : ColTree.ok E8.data.dim (codesOf E8.data.codes 238) 238
    (tabs.getD 238 .leaf) = true := by decide +kernel

/-- The table of the root element 239 agrees with the structure constants. -/
theorem ok_19 : ColTree.ok E8.data.dim (codesOf E8.data.codes 239) 239
    (tabs.getD 239 .leaf) = true := by decide +kernel

/-- The tables of the root elements 220 to 239 agree with the structure constants. -/
theorem ok : ∀ i < 20, ColTree.ok E8.data.dim (codesOf E8.data.codes (20 * 11 + i))
    (20 * 11 + i) (tabs.getD (20 * 11 + i) .leaf) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Ok11
