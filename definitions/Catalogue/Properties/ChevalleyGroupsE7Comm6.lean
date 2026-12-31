import Catalogue.Properties.ChevalleyGroupsE7Tables

/-! The commutator relations and the inverses of the root elements 108 to 125 of type
$E_7$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE7Comm6

open Catalogue.Properties.ChevalleyGroupsE7Tables

/-- The commutator relation and the inverse of the root element 108 hold. -/
theorem check_0 : (checkComm (commOf 108) && checkInv 108) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 109 hold. -/
theorem check_1 : (checkComm (commOf 109) && checkInv 109) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 110 hold. -/
theorem check_2 : (checkComm (commOf 110) && checkInv 110) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 111 hold. -/
theorem check_3 : (checkComm (commOf 111) && checkInv 111) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 112 hold. -/
theorem check_4 : (checkComm (commOf 112) && checkInv 112) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 113 hold. -/
theorem check_5 : (checkComm (commOf 113) && checkInv 113) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 114 hold. -/
theorem check_6 : (checkComm (commOf 114) && checkInv 114) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 115 hold. -/
theorem check_7 : (checkComm (commOf 115) && checkInv 115) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 116 hold. -/
theorem check_8 : (checkComm (commOf 116) && checkInv 116) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 117 hold. -/
theorem check_9 : (checkComm (commOf 117) && checkInv 117) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 118 hold. -/
theorem check_10 : (checkComm (commOf 118) && checkInv 118) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 119 hold. -/
theorem check_11 : (checkComm (commOf 119) && checkInv 119) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 120 hold. -/
theorem check_12 : (checkComm (commOf 120) && checkInv 120) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 121 hold. -/
theorem check_13 : (checkComm (commOf 121) && checkInv 121) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 122 hold. -/
theorem check_14 : (checkComm (commOf 122) && checkInv 122) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 123 hold. -/
theorem check_15 : (checkComm (commOf 123) && checkInv 123) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 124 hold. -/
theorem check_16 : (checkComm (commOf 124) && checkInv 124) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 125 hold. -/
theorem check_17 : (checkComm (commOf 125) && checkInv 125) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 108 to 125 hold. -/
theorem check : ∀ i < 18, (checkComm (commOf (18 * 6 + i)) && checkInv (18 * 6 + i)) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE7Comm6
