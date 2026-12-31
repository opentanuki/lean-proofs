import Catalogue.Properties.ChevalleyGroupsE6Tables

/-! The tables of the root elements 48 to 59 of type $E_6$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE6Ok4

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE6Tables

/-- The table of the root element 48 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E6.data.dim (codesOf E6.data.codes 48) 48
    (tabs.getD 48 .leaf) = true := by decide +kernel

/-- The table of the root element 49 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E6.data.dim (codesOf E6.data.codes 49) 49
    (tabs.getD 49 .leaf) = true := by decide +kernel

/-- The table of the root element 50 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E6.data.dim (codesOf E6.data.codes 50) 50
    (tabs.getD 50 .leaf) = true := by decide +kernel

/-- The table of the root element 51 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E6.data.dim (codesOf E6.data.codes 51) 51
    (tabs.getD 51 .leaf) = true := by decide +kernel

/-- The table of the root element 52 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E6.data.dim (codesOf E6.data.codes 52) 52
    (tabs.getD 52 .leaf) = true := by decide +kernel

/-- The table of the root element 53 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E6.data.dim (codesOf E6.data.codes 53) 53
    (tabs.getD 53 .leaf) = true := by decide +kernel

/-- The table of the root element 54 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E6.data.dim (codesOf E6.data.codes 54) 54
    (tabs.getD 54 .leaf) = true := by decide +kernel

/-- The table of the root element 55 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E6.data.dim (codesOf E6.data.codes 55) 55
    (tabs.getD 55 .leaf) = true := by decide +kernel

/-- The table of the root element 56 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E6.data.dim (codesOf E6.data.codes 56) 56
    (tabs.getD 56 .leaf) = true := by decide +kernel

/-- The table of the root element 57 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E6.data.dim (codesOf E6.data.codes 57) 57
    (tabs.getD 57 .leaf) = true := by decide +kernel

/-- The table of the root element 58 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E6.data.dim (codesOf E6.data.codes 58) 58
    (tabs.getD 58 .leaf) = true := by decide +kernel

/-- The table of the root element 59 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E6.data.dim (codesOf E6.data.codes 59) 59
    (tabs.getD 59 .leaf) = true := by decide +kernel

/-- The tables of the root elements 48 to 59 agree with the structure constants. -/
theorem ok : ∀ i < 12, ColTree.ok E6.data.dim (codesOf E6.data.codes (12 * 4 + i))
    (12 * 4 + i) (tabs.getD (12 * 4 + i) .leaf) = true := by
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
  | i + 12, hi => exact absurd hi (by omega)

end Catalogue.Properties.ChevalleyGroupsE6Ok4
