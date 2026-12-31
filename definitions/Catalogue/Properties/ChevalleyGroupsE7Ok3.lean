import Catalogue.Properties.ChevalleyGroupsE7Tables

/-! The tables of the root elements 54 to 71 of type $E_7$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE7Ok3

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE7Tables

/-- The table of the root element 54 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E7.data.dim (codesOf E7.data.codes 54) 54
    (tabs.getD 54 .leaf) = true := by decide +kernel

/-- The table of the root element 55 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E7.data.dim (codesOf E7.data.codes 55) 55
    (tabs.getD 55 .leaf) = true := by decide +kernel

/-- The table of the root element 56 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E7.data.dim (codesOf E7.data.codes 56) 56
    (tabs.getD 56 .leaf) = true := by decide +kernel

/-- The table of the root element 57 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E7.data.dim (codesOf E7.data.codes 57) 57
    (tabs.getD 57 .leaf) = true := by decide +kernel

/-- The table of the root element 58 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E7.data.dim (codesOf E7.data.codes 58) 58
    (tabs.getD 58 .leaf) = true := by decide +kernel

/-- The table of the root element 59 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E7.data.dim (codesOf E7.data.codes 59) 59
    (tabs.getD 59 .leaf) = true := by decide +kernel

/-- The table of the root element 60 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E7.data.dim (codesOf E7.data.codes 60) 60
    (tabs.getD 60 .leaf) = true := by decide +kernel

/-- The table of the root element 61 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E7.data.dim (codesOf E7.data.codes 61) 61
    (tabs.getD 61 .leaf) = true := by decide +kernel

/-- The table of the root element 62 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E7.data.dim (codesOf E7.data.codes 62) 62
    (tabs.getD 62 .leaf) = true := by decide +kernel

/-- The table of the root element 63 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E7.data.dim (codesOf E7.data.codes 63) 63
    (tabs.getD 63 .leaf) = true := by decide +kernel

/-- The table of the root element 64 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E7.data.dim (codesOf E7.data.codes 64) 64
    (tabs.getD 64 .leaf) = true := by decide +kernel

/-- The table of the root element 65 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E7.data.dim (codesOf E7.data.codes 65) 65
    (tabs.getD 65 .leaf) = true := by decide +kernel

/-- The table of the root element 66 agrees with the structure constants. -/
theorem ok_12 : ColTree.ok E7.data.dim (codesOf E7.data.codes 66) 66
    (tabs.getD 66 .leaf) = true := by decide +kernel

/-- The table of the root element 67 agrees with the structure constants. -/
theorem ok_13 : ColTree.ok E7.data.dim (codesOf E7.data.codes 67) 67
    (tabs.getD 67 .leaf) = true := by decide +kernel

/-- The table of the root element 68 agrees with the structure constants. -/
theorem ok_14 : ColTree.ok E7.data.dim (codesOf E7.data.codes 68) 68
    (tabs.getD 68 .leaf) = true := by decide +kernel

/-- The table of the root element 69 agrees with the structure constants. -/
theorem ok_15 : ColTree.ok E7.data.dim (codesOf E7.data.codes 69) 69
    (tabs.getD 69 .leaf) = true := by decide +kernel

/-- The table of the root element 70 agrees with the structure constants. -/
theorem ok_16 : ColTree.ok E7.data.dim (codesOf E7.data.codes 70) 70
    (tabs.getD 70 .leaf) = true := by decide +kernel

/-- The table of the root element 71 agrees with the structure constants. -/
theorem ok_17 : ColTree.ok E7.data.dim (codesOf E7.data.codes 71) 71
    (tabs.getD 71 .leaf) = true := by decide +kernel

/-- The tables of the root elements 54 to 71 agree with the structure constants. -/
theorem ok : ∀ i < 18, ColTree.ok E7.data.dim (codesOf E7.data.codes (18 * 3 + i))
    (18 * 3 + i) (tabs.getD (18 * 3 + i) .leaf) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE7Ok3
