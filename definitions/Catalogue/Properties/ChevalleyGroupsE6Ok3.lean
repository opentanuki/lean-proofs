import Catalogue.Properties.ChevalleyGroupsE6Tables

/-! The tables of the root elements 36 to 47 of type $E_6$ agree with the
structure constants. -/

namespace Catalogue.Properties.ChevalleyGroupsE6Ok3

open Catalogue.Properties.ChevalleyRootElements Catalogue.SimpleGroupsData Catalogue.Properties.ChevalleyGroupsE6Tables

/-- The table of the root element 36 agrees with the structure constants. -/
theorem ok_0 : ColTree.ok E6.data.dim (codesOf E6.data.codes 36) 36
    (tabs.getD 36 .leaf) = true := by decide +kernel

/-- The table of the root element 37 agrees with the structure constants. -/
theorem ok_1 : ColTree.ok E6.data.dim (codesOf E6.data.codes 37) 37
    (tabs.getD 37 .leaf) = true := by decide +kernel

/-- The table of the root element 38 agrees with the structure constants. -/
theorem ok_2 : ColTree.ok E6.data.dim (codesOf E6.data.codes 38) 38
    (tabs.getD 38 .leaf) = true := by decide +kernel

/-- The table of the root element 39 agrees with the structure constants. -/
theorem ok_3 : ColTree.ok E6.data.dim (codesOf E6.data.codes 39) 39
    (tabs.getD 39 .leaf) = true := by decide +kernel

/-- The table of the root element 40 agrees with the structure constants. -/
theorem ok_4 : ColTree.ok E6.data.dim (codesOf E6.data.codes 40) 40
    (tabs.getD 40 .leaf) = true := by decide +kernel

/-- The table of the root element 41 agrees with the structure constants. -/
theorem ok_5 : ColTree.ok E6.data.dim (codesOf E6.data.codes 41) 41
    (tabs.getD 41 .leaf) = true := by decide +kernel

/-- The table of the root element 42 agrees with the structure constants. -/
theorem ok_6 : ColTree.ok E6.data.dim (codesOf E6.data.codes 42) 42
    (tabs.getD 42 .leaf) = true := by decide +kernel

/-- The table of the root element 43 agrees with the structure constants. -/
theorem ok_7 : ColTree.ok E6.data.dim (codesOf E6.data.codes 43) 43
    (tabs.getD 43 .leaf) = true := by decide +kernel

/-- The table of the root element 44 agrees with the structure constants. -/
theorem ok_8 : ColTree.ok E6.data.dim (codesOf E6.data.codes 44) 44
    (tabs.getD 44 .leaf) = true := by decide +kernel

/-- The table of the root element 45 agrees with the structure constants. -/
theorem ok_9 : ColTree.ok E6.data.dim (codesOf E6.data.codes 45) 45
    (tabs.getD 45 .leaf) = true := by decide +kernel

/-- The table of the root element 46 agrees with the structure constants. -/
theorem ok_10 : ColTree.ok E6.data.dim (codesOf E6.data.codes 46) 46
    (tabs.getD 46 .leaf) = true := by decide +kernel

/-- The table of the root element 47 agrees with the structure constants. -/
theorem ok_11 : ColTree.ok E6.data.dim (codesOf E6.data.codes 47) 47
    (tabs.getD 47 .leaf) = true := by decide +kernel

/-- The tables of the root elements 36 to 47 agree with the structure constants. -/
theorem ok : ∀ i < 12, ColTree.ok E6.data.dim (codesOf E6.data.codes (12 * 3 + i))
    (12 * 3 + i) (tabs.getD (12 * 3 + i) .leaf) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE6Ok3
