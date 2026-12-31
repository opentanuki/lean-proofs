import Catalogue.Properties.ChevalleyGroupsE7Tables

/-! The commutator relations and the inverses of the root elements 18 to 35 of type
$E_7$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE7Comm1

open Catalogue.Properties.ChevalleyGroupsE7Tables

/-- The commutator relation and the inverse of the root element 18 hold. -/
theorem check_0 : (checkComm (commOf 18) && checkInv 18) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 19 hold. -/
theorem check_1 : (checkComm (commOf 19) && checkInv 19) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 20 hold. -/
theorem check_2 : (checkComm (commOf 20) && checkInv 20) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 21 hold. -/
theorem check_3 : (checkComm (commOf 21) && checkInv 21) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 22 hold. -/
theorem check_4 : (checkComm (commOf 22) && checkInv 22) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 23 hold. -/
theorem check_5 : (checkComm (commOf 23) && checkInv 23) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 24 hold. -/
theorem check_6 : (checkComm (commOf 24) && checkInv 24) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 25 hold. -/
theorem check_7 : (checkComm (commOf 25) && checkInv 25) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 26 hold. -/
theorem check_8 : (checkComm (commOf 26) && checkInv 26) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 27 hold. -/
theorem check_9 : (checkComm (commOf 27) && checkInv 27) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 28 hold. -/
theorem check_10 : (checkComm (commOf 28) && checkInv 28) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 29 hold. -/
theorem check_11 : (checkComm (commOf 29) && checkInv 29) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 30 hold. -/
theorem check_12 : (checkComm (commOf 30) && checkInv 30) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 31 hold. -/
theorem check_13 : (checkComm (commOf 31) && checkInv 31) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 32 hold. -/
theorem check_14 : (checkComm (commOf 32) && checkInv 32) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 33 hold. -/
theorem check_15 : (checkComm (commOf 33) && checkInv 33) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 34 hold. -/
theorem check_16 : (checkComm (commOf 34) && checkInv 34) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 35 hold. -/
theorem check_17 : (checkComm (commOf 35) && checkInv 35) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 18 to 35 hold. -/
theorem check : ∀ i < 18, (checkComm (commOf (18 * 1 + i)) && checkInv (18 * 1 + i)) = true := by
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
  | 12, _ => exact check_12
  | 13, _ => exact check_13
  | 14, _ => exact check_14
  | 15, _ => exact check_15
  | 16, _ => exact check_16
  | 17, _ => exact check_17
  | i + 18, hi => exact absurd hi (by omega)

end Catalogue.Properties.ChevalleyGroupsE7Comm1
