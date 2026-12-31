import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The tables of the root elements 20 to 39 of type $E_8$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Ok1

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The table of the root element 20 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E8.data.dim (codesOf E8.data.codes 20) 20
    (tabs.getD 20 .leaf) = true := by decide +kernel

/-- The table of the root element 21 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E8.data.dim (codesOf E8.data.codes 21) 21
    (tabs.getD 21 .leaf) = true := by decide +kernel

/-- The table of the root element 22 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E8.data.dim (codesOf E8.data.codes 22) 22
    (tabs.getD 22 .leaf) = true := by decide +kernel

/-- The table of the root element 23 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E8.data.dim (codesOf E8.data.codes 23) 23
    (tabs.getD 23 .leaf) = true := by decide +kernel

/-- The table of the root element 24 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E8.data.dim (codesOf E8.data.codes 24) 24
    (tabs.getD 24 .leaf) = true := by decide +kernel

/-- The table of the root element 25 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E8.data.dim (codesOf E8.data.codes 25) 25
    (tabs.getD 25 .leaf) = true := by decide +kernel

/-- The table of the root element 26 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E8.data.dim (codesOf E8.data.codes 26) 26
    (tabs.getD 26 .leaf) = true := by decide +kernel

/-- The table of the root element 27 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E8.data.dim (codesOf E8.data.codes 27) 27
    (tabs.getD 27 .leaf) = true := by decide +kernel

/-- The table of the root element 28 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E8.data.dim (codesOf E8.data.codes 28) 28
    (tabs.getD 28 .leaf) = true := by decide +kernel

/-- The table of the root element 29 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E8.data.dim (codesOf E8.data.codes 29) 29
    (tabs.getD 29 .leaf) = true := by decide +kernel

/-- The table of the root element 30 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E8.data.dim (codesOf E8.data.codes 30) 30
    (tabs.getD 30 .leaf) = true := by decide +kernel

/-- The table of the root element 31 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E8.data.dim (codesOf E8.data.codes 31) 31
    (tabs.getD 31 .leaf) = true := by decide +kernel

/-- The table of the root element 32 agrees with the structure constants. -/
theorem ok_12 : ColTree.ok E8.data.dim (codesOf E8.data.codes 32) 32
    (tabs.getD 32 .leaf) = true := by decide +kernel

/-- The table of the root element 33 agrees with the structure constants. -/
theorem ok_13 : ColTree.ok E8.data.dim (codesOf E8.data.codes 33) 33
    (tabs.getD 33 .leaf) = true := by decide +kernel

/-- The table of the root element 34 agrees with the structure constants. -/
theorem ok_14 : ColTree.ok E8.data.dim (codesOf E8.data.codes 34) 34
    (tabs.getD 34 .leaf) = true := by decide +kernel

/-- The table of the root element 35 agrees with the structure constants. -/
theorem ok_15 : ColTree.ok E8.data.dim (codesOf E8.data.codes 35) 35
    (tabs.getD 35 .leaf) = true := by decide +kernel

/-- The table of the root element 36 agrees with the structure constants. -/
theorem ok_16 : ColTree.ok E8.data.dim (codesOf E8.data.codes 36) 36
    (tabs.getD 36 .leaf) = true := by decide +kernel

/-- The table of the root element 37 agrees with the structure constants. -/
theorem ok_17 : ColTree.ok E8.data.dim (codesOf E8.data.codes 37) 37
    (tabs.getD 37 .leaf) = true := by decide +kernel

/-- The table of the root element 38 agrees with the structure constants. -/
theorem ok_18 : ColTree.ok E8.data.dim (codesOf E8.data.codes 38) 38
    (tabs.getD 38 .leaf) = true := by decide +kernel

/-- The table of the root element 39 agrees with the structure constants. -/
theorem ok_19 : ColTree.ok E8.data.dim (codesOf E8.data.codes 39) 39
    (tabs.getD 39 .leaf) = true := by decide +kernel

/-- The tables of the root elements 20 to 39 agree with the structure constants. -/
theorem ok : ∀ i < 20, ColTree.ok E8.data.dim (codesOf E8.data.codes (20 * 1 + i))
    (20 * 1 + i) (tabs.getD (20 * 1 + i) .leaf) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Ok1
