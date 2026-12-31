import Catalogue.Properties.ChevalleyGroupsE6Tables

/-! The commutator relations and the inverses of the root elements 48 to 59 of type
$E_6$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE6Comm4

open Catalogue.Properties.ChevalleyGroupsE6Tables

/-- The commutator relation and the inverse of the root element 48 hold. -/
theorem check_0 : (checkComm (commOf 48) && checkInv 48) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 49 hold. -/
theorem check_1 : (checkComm (commOf 49) && checkInv 49) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 50 hold. -/
theorem check_2 : (checkComm (commOf 50) && checkInv 50) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 51 hold. -/
theorem check_3 : (checkComm (commOf 51) && checkInv 51) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 52 hold. -/
theorem check_4 : (checkComm (commOf 52) && checkInv 52) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 53 hold. -/
theorem check_5 : (checkComm (commOf 53) && checkInv 53) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 54 hold. -/
theorem check_6 : (checkComm (commOf 54) && checkInv 54) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 55 hold. -/
theorem check_7 : (checkComm (commOf 55) && checkInv 55) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 56 hold. -/
theorem check_8 : (checkComm (commOf 56) && checkInv 56) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 57 hold. -/
theorem check_9 : (checkComm (commOf 57) && checkInv 57) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 58 hold. -/
theorem check_10 : (checkComm (commOf 58) && checkInv 58) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 59 hold. -/
theorem check_11 : (checkComm (commOf 59) && checkInv 59) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 48 to 59 hold. -/
theorem check : ∀ i < 12, (checkComm (commOf (12 * 4 + i)) && checkInv (12 * 4 + i)) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE6Comm4
