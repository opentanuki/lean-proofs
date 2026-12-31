import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The commutator relations and the inverses of the root elements 120 to 139 of type
$E_8$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Comm6

open Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The commutator relation and the inverse of the root element 120 hold. -/
theorem check_0 : (checkComm (commOf 120) && checkInv 120) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 121 hold. -/
theorem check_1 : (checkComm (commOf 121) && checkInv 121) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 122 hold. -/
theorem check_2 : (checkComm (commOf 122) && checkInv 122) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 123 hold. -/
theorem check_3 : (checkComm (commOf 123) && checkInv 123) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 124 hold. -/
theorem check_4 : (checkComm (commOf 124) && checkInv 124) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 125 hold. -/
theorem check_5 : (checkComm (commOf 125) && checkInv 125) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 126 hold. -/
theorem check_6 : (checkComm (commOf 126) && checkInv 126) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 127 hold. -/
theorem check_7 : (checkComm (commOf 127) && checkInv 127) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 128 hold. -/
theorem check_8 : (checkComm (commOf 128) && checkInv 128) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 129 hold. -/
theorem check_9 : (checkComm (commOf 129) && checkInv 129) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 130 hold. -/
theorem check_10 : (checkComm (commOf 130) && checkInv 130) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 131 hold. -/
theorem check_11 : (checkComm (commOf 131) && checkInv 131) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 132 hold. -/
theorem check_12 : (checkComm (commOf 132) && checkInv 132) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 133 hold. -/
theorem check_13 : (checkComm (commOf 133) && checkInv 133) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 134 hold. -/
theorem check_14 : (checkComm (commOf 134) && checkInv 134) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 135 hold. -/
theorem check_15 : (checkComm (commOf 135) && checkInv 135) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 136 hold. -/
theorem check_16 : (checkComm (commOf 136) && checkInv 136) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 137 hold. -/
theorem check_17 : (checkComm (commOf 137) && checkInv 137) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 138 hold. -/
theorem check_18 : (checkComm (commOf 138) && checkInv 138) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 139 hold. -/
theorem check_19 : (checkComm (commOf 139) && checkInv 139) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 120 to 139 hold. -/
theorem check : ∀ i < 20, (checkComm (commOf (20 * 6 + i)) && checkInv (20 * 6 + i)) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Comm6
