import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The commutator relations and the inverses of the root elements 80 to 99 of type
$E_8$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Comm4

open Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The commutator relation and the inverse of the root element 80 hold. -/
theorem check_0 : (checkComm (commOf 80) && checkInv 80) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 81 hold. -/
theorem check_1 : (checkComm (commOf 81) && checkInv 81) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 82 hold. -/
theorem check_2 : (checkComm (commOf 82) && checkInv 82) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 83 hold. -/
theorem check_3 : (checkComm (commOf 83) && checkInv 83) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 84 hold. -/
theorem check_4 : (checkComm (commOf 84) && checkInv 84) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 85 hold. -/
theorem check_5 : (checkComm (commOf 85) && checkInv 85) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 86 hold. -/
theorem check_6 : (checkComm (commOf 86) && checkInv 86) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 87 hold. -/
theorem check_7 : (checkComm (commOf 87) && checkInv 87) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 88 hold. -/
theorem check_8 : (checkComm (commOf 88) && checkInv 88) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 89 hold. -/
theorem check_9 : (checkComm (commOf 89) && checkInv 89) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 90 hold. -/
theorem check_10 : (checkComm (commOf 90) && checkInv 90) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 91 hold. -/
theorem check_11 : (checkComm (commOf 91) && checkInv 91) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 92 hold. -/
theorem check_12 : (checkComm (commOf 92) && checkInv 92) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 93 hold. -/
theorem check_13 : (checkComm (commOf 93) && checkInv 93) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 94 hold. -/
theorem check_14 : (checkComm (commOf 94) && checkInv 94) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 95 hold. -/
theorem check_15 : (checkComm (commOf 95) && checkInv 95) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 96 hold. -/
theorem check_16 : (checkComm (commOf 96) && checkInv 96) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 97 hold. -/
theorem check_17 : (checkComm (commOf 97) && checkInv 97) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 98 hold. -/
theorem check_18 : (checkComm (commOf 98) && checkInv 98) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 99 hold. -/
theorem check_19 : (checkComm (commOf 99) && checkInv 99) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 80 to 99 hold. -/
theorem check : ∀ i < 20, (checkComm (commOf (20 * 4 + i)) && checkInv (20 * 4 + i)) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Comm4
