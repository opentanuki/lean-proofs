import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The commutator relations and the inverses of the root elements 60 to 79 of type
$E_8$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Comm3

open Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The commutator relation and the inverse of the root element 60 hold. -/
theorem check_0 : (checkComm (commOf 60) && checkInv 60) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 61 hold. -/
theorem check_1 : (checkComm (commOf 61) && checkInv 61) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 62 hold. -/
theorem check_2 : (checkComm (commOf 62) && checkInv 62) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 63 hold. -/
theorem check_3 : (checkComm (commOf 63) && checkInv 63) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 64 hold. -/
theorem check_4 : (checkComm (commOf 64) && checkInv 64) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 65 hold. -/
theorem check_5 : (checkComm (commOf 65) && checkInv 65) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 66 hold. -/
theorem check_6 : (checkComm (commOf 66) && checkInv 66) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 67 hold. -/
theorem check_7 : (checkComm (commOf 67) && checkInv 67) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 68 hold. -/
theorem check_8 : (checkComm (commOf 68) && checkInv 68) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 69 hold. -/
theorem check_9 : (checkComm (commOf 69) && checkInv 69) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 70 hold. -/
theorem check_10 : (checkComm (commOf 70) && checkInv 70) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 71 hold. -/
theorem check_11 : (checkComm (commOf 71) && checkInv 71) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 72 hold. -/
theorem check_12 : (checkComm (commOf 72) && checkInv 72) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 73 hold. -/
theorem check_13 : (checkComm (commOf 73) && checkInv 73) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 74 hold. -/
theorem check_14 : (checkComm (commOf 74) && checkInv 74) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 75 hold. -/
theorem check_15 : (checkComm (commOf 75) && checkInv 75) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 76 hold. -/
theorem check_16 : (checkComm (commOf 76) && checkInv 76) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 77 hold. -/
theorem check_17 : (checkComm (commOf 77) && checkInv 77) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 78 hold. -/
theorem check_18 : (checkComm (commOf 78) && checkInv 78) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 79 hold. -/
theorem check_19 : (checkComm (commOf 79) && checkInv 79) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 60 to 79 hold. -/
theorem check : ∀ i < 20, (checkComm (commOf (20 * 3 + i)) && checkInv (20 * 3 + i)) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Comm3
