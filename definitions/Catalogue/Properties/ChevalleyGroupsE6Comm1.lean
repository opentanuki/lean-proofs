import Catalogue.Properties.ChevalleyGroupsE6Tables

/-! The commutator relations and the inverses of the root elements 12 to 23 of type
$E_6$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE6Comm1

open Catalogue.Properties.ChevalleyGroupsE6Tables

/-- The commutator relation and the inverse of the root element 12 hold. -/
theorem check_0 : (checkComm (commOf 12) && checkInv 12) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 13 hold. -/
theorem check_1 : (checkComm (commOf 13) && checkInv 13) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 14 hold. -/
theorem check_2 : (checkComm (commOf 14) && checkInv 14) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 15 hold. -/
theorem check_3 : (checkComm (commOf 15) && checkInv 15) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 16 hold. -/
theorem check_4 : (checkComm (commOf 16) && checkInv 16) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 17 hold. -/
theorem check_5 : (checkComm (commOf 17) && checkInv 17) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 18 hold. -/
theorem check_6 : (checkComm (commOf 18) && checkInv 18) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 19 hold. -/
theorem check_7 : (checkComm (commOf 19) && checkInv 19) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 20 hold. -/
theorem check_8 : (checkComm (commOf 20) && checkInv 20) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 21 hold. -/
theorem check_9 : (checkComm (commOf 21) && checkInv 21) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 22 hold. -/
theorem check_10 : (checkComm (commOf 22) && checkInv 22) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 23 hold. -/
theorem check_11 : (checkComm (commOf 23) && checkInv 23) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 12 to 23 hold. -/
theorem check : ∀ i < 12, (checkComm (commOf (12 * 1 + i)) && checkInv (12 * 1 + i)) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE6Comm1
