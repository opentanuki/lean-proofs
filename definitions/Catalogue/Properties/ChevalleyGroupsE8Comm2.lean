import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The commutator relations and the inverses of the root elements 40 to 59 of type
$E_8$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Comm2

open Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The commutator relation and the inverse of the root element 40 hold. -/
theorem check_0 : (checkComm (commOf 40) && checkInv 40) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 41 hold. -/
theorem check_1 : (checkComm (commOf 41) && checkInv 41) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 42 hold. -/
theorem check_2 : (checkComm (commOf 42) && checkInv 42) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 43 hold. -/
theorem check_3 : (checkComm (commOf 43) && checkInv 43) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 44 hold. -/
theorem check_4 : (checkComm (commOf 44) && checkInv 44) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 45 hold. -/
theorem check_5 : (checkComm (commOf 45) && checkInv 45) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 46 hold. -/
theorem check_6 : (checkComm (commOf 46) && checkInv 46) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 47 hold. -/
theorem check_7 : (checkComm (commOf 47) && checkInv 47) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 48 hold. -/
theorem check_8 : (checkComm (commOf 48) && checkInv 48) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 49 hold. -/
theorem check_9 : (checkComm (commOf 49) && checkInv 49) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 50 hold. -/
theorem check_10 : (checkComm (commOf 50) && checkInv 50) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 51 hold. -/
theorem check_11 : (checkComm (commOf 51) && checkInv 51) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 52 hold. -/
theorem check_12 : (checkComm (commOf 52) && checkInv 52) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 53 hold. -/
theorem check_13 : (checkComm (commOf 53) && checkInv 53) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 54 hold. -/
theorem check_14 : (checkComm (commOf 54) && checkInv 54) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 55 hold. -/
theorem check_15 : (checkComm (commOf 55) && checkInv 55) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 56 hold. -/
theorem check_16 : (checkComm (commOf 56) && checkInv 56) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 57 hold. -/
theorem check_17 : (checkComm (commOf 57) && checkInv 57) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 58 hold. -/
theorem check_18 : (checkComm (commOf 58) && checkInv 58) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 59 hold. -/
theorem check_19 : (checkComm (commOf 59) && checkInv 59) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 40 to 59 hold. -/
theorem check : ∀ i < 20, (checkComm (commOf (20 * 2 + i)) && checkInv (20 * 2 + i)) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Comm2
