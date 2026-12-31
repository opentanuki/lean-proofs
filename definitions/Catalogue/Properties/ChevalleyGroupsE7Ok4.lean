import Catalogue.Properties.ChevalleyGroupsE7Tables

/-! The tables of the root elements 72 to 89 of type $E_7$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE7Ok4

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE7Tables

/-- The table of the root element 72 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E7.data.dim (codesOf E7.data.codes 72) 72
    (tabs.getD 72 .leaf) = true := by decide +kernel

/-- The table of the root element 73 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E7.data.dim (codesOf E7.data.codes 73) 73
    (tabs.getD 73 .leaf) = true := by decide +kernel

/-- The table of the root element 74 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E7.data.dim (codesOf E7.data.codes 74) 74
    (tabs.getD 74 .leaf) = true := by decide +kernel

/-- The table of the root element 75 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E7.data.dim (codesOf E7.data.codes 75) 75
    (tabs.getD 75 .leaf) = true := by decide +kernel

/-- The table of the root element 76 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E7.data.dim (codesOf E7.data.codes 76) 76
    (tabs.getD 76 .leaf) = true := by decide +kernel

/-- The table of the root element 77 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E7.data.dim (codesOf E7.data.codes 77) 77
    (tabs.getD 77 .leaf) = true := by decide +kernel

/-- The table of the root element 78 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E7.data.dim (codesOf E7.data.codes 78) 78
    (tabs.getD 78 .leaf) = true := by decide +kernel

/-- The table of the root element 79 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E7.data.dim (codesOf E7.data.codes 79) 79
    (tabs.getD 79 .leaf) = true := by decide +kernel

/-- The table of the root element 80 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E7.data.dim (codesOf E7.data.codes 80) 80
    (tabs.getD 80 .leaf) = true := by decide +kernel

/-- The table of the root element 81 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E7.data.dim (codesOf E7.data.codes 81) 81
    (tabs.getD 81 .leaf) = true := by decide +kernel

/-- The table of the root element 82 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E7.data.dim (codesOf E7.data.codes 82) 82
    (tabs.getD 82 .leaf) = true := by decide +kernel

/-- The table of the root element 83 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E7.data.dim (codesOf E7.data.codes 83) 83
    (tabs.getD 83 .leaf) = true := by decide +kernel

/-- The table of the root element 84 agrees with the structure constants. -/
theorem ok_12 : ColTree.ok E7.data.dim (codesOf E7.data.codes 84) 84
    (tabs.getD 84 .leaf) = true := by decide +kernel

/-- The table of the root element 85 agrees with the structure constants. -/
theorem ok_13 : ColTree.ok E7.data.dim (codesOf E7.data.codes 85) 85
    (tabs.getD 85 .leaf) = true := by decide +kernel

/-- The table of the root element 86 agrees with the structure constants. -/
theorem ok_14 : ColTree.ok E7.data.dim (codesOf E7.data.codes 86) 86
    (tabs.getD 86 .leaf) = true := by decide +kernel

/-- The table of the root element 87 agrees with the structure constants. -/
theorem ok_15 : ColTree.ok E7.data.dim (codesOf E7.data.codes 87) 87
    (tabs.getD 87 .leaf) = true := by decide +kernel

/-- The table of the root element 88 agrees with the structure constants. -/
theorem ok_16 : ColTree.ok E7.data.dim (codesOf E7.data.codes 88) 88
    (tabs.getD 88 .leaf) = true := by decide +kernel

/-- The table of the root element 89 agrees with the structure constants. -/
theorem ok_17 : ColTree.ok E7.data.dim (codesOf E7.data.codes 89) 89
    (tabs.getD 89 .leaf) = true := by decide +kernel

/-- The tables of the root elements 72 to 89 agree with the structure constants. -/
theorem ok : ∀ i < 18, ColTree.ok E7.data.dim (codesOf E7.data.codes (18 * 4 + i))
    (18 * 4 + i) (tabs.getD (18 * 4 + i) .leaf) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE7Ok4
