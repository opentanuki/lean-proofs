import Catalogue.Properties.ChevalleyGroupsE6Tables

/-! The commutator relations and the inverses of the root elements 36 to 47 of type
$E_6$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE6Comm3

open Catalogue.Properties.ChevalleyGroupsE6Tables

/-- The commutator relation and the inverse of the root element 36 hold. -/
theorem check_0 : (checkComm (commOf 36) && checkInv 36) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 37 hold. -/
theorem check_1 : (checkComm (commOf 37) && checkInv 37) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 38 hold. -/
theorem check_2 : (checkComm (commOf 38) && checkInv 38) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 39 hold. -/
theorem check_3 : (checkComm (commOf 39) && checkInv 39) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 40 hold. -/
theorem check_4 : (checkComm (commOf 40) && checkInv 40) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 41 hold. -/
theorem check_5 : (checkComm (commOf 41) && checkInv 41) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 42 hold. -/
theorem check_6 : (checkComm (commOf 42) && checkInv 42) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 43 hold. -/
theorem check_7 : (checkComm (commOf 43) && checkInv 43) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 44 hold. -/
theorem check_8 : (checkComm (commOf 44) && checkInv 44) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 45 hold. -/
theorem check_9 : (checkComm (commOf 45) && checkInv 45) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 46 hold. -/
theorem check_10 : (checkComm (commOf 46) && checkInv 46) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 47 hold. -/
theorem check_11 : (checkComm (commOf 47) && checkInv 47) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 36 to 47 hold. -/
theorem check : ∀ i < 12, (checkComm (commOf (12 * 3 + i)) && checkInv (12 * 3 + i)) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact check_0
  | 1, _ => exact check_1
  | 2, _ => exact check_2
  | 3, _ => exact check_3
  | 4, _ => exact check_4
  | 5, _ => exact check_5
  | 6, _ => exact check_6
  | 7, _ => exact check_7
  | 8, _ => exact check_8
  | 9, _ => exact check_9
  | 10, _ => exact check_10
  | 11, _ => exact check_11
  | i + 12, hi => exact absurd hi (by omega)

end Catalogue.Properties.ChevalleyGroupsE6Comm3
