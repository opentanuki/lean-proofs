import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The commutator relations and the inverses of the root elements 0 to 19 of type
$E_8$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Comm0

open Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The commutator relation and the inverse of the root element 0 hold. -/
theorem check_0 : (checkComm (commOf 0) && checkInv 0) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 1 hold. -/
theorem check_1 : (checkComm (commOf 1) && checkInv 1) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 2 hold. -/
theorem check_2 : (checkComm (commOf 2) && checkInv 2) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 3 hold. -/
theorem check_3 : (checkComm (commOf 3) && checkInv 3) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 4 hold. -/
theorem check_4 : (checkComm (commOf 4) && checkInv 4) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 5 hold. -/
theorem check_5 : (checkComm (commOf 5) && checkInv 5) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 6 hold. -/
theorem check_6 : (checkComm (commOf 6) && checkInv 6) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 7 hold. -/
theorem check_7 : (checkComm (commOf 7) && checkInv 7) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 8 hold. -/
theorem check_8 : (checkComm (commOf 8) && checkInv 8) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 9 hold. -/
theorem check_9 : (checkComm (commOf 9) && checkInv 9) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 10 hold. -/
theorem check_10 : (checkComm (commOf 10) && checkInv 10) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 11 hold. -/
theorem check_11 : (checkComm (commOf 11) && checkInv 11) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 12 hold. -/
theorem check_12 : (checkComm (commOf 12) && checkInv 12) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 13 hold. -/
theorem check_13 : (checkComm (commOf 13) && checkInv 13) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 14 hold. -/
theorem check_14 : (checkComm (commOf 14) && checkInv 14) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 15 hold. -/
theorem check_15 : (checkComm (commOf 15) && checkInv 15) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 16 hold. -/
theorem check_16 : (checkComm (commOf 16) && checkInv 16) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 17 hold. -/
theorem check_17 : (checkComm (commOf 17) && checkInv 17) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 18 hold. -/
theorem check_18 : (checkComm (commOf 18) && checkInv 18) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 19 hold. -/
theorem check_19 : (checkComm (commOf 19) && checkInv 19) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 0 to 19 hold. -/
theorem check : ∀ i < 20, (checkComm (commOf (20 * 0 + i)) && checkInv (20 * 0 + i)) = true := by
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
  | 18, _ => exact check_18
  | 19, _ => exact check_19
  | i + 20, hi => exact absurd hi (by omega)

end Catalogue.Properties.ChevalleyGroupsE8Comm0
