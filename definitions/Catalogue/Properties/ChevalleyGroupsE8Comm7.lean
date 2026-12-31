import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The commutator relations and the inverses of the root elements 140 to 159 of type
$E_8$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Comm7

open Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The commutator relation and the inverse of the root element 140 hold. -/
theorem check_0 : (checkComm (commOf 140) && checkInv 140) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 141 hold. -/
theorem check_1 : (checkComm (commOf 141) && checkInv 141) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 142 hold. -/
theorem check_2 : (checkComm (commOf 142) && checkInv 142) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 143 hold. -/
theorem check_3 : (checkComm (commOf 143) && checkInv 143) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 144 hold. -/
theorem check_4 : (checkComm (commOf 144) && checkInv 144) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 145 hold. -/
theorem check_5 : (checkComm (commOf 145) && checkInv 145) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 146 hold. -/
theorem check_6 : (checkComm (commOf 146) && checkInv 146) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 147 hold. -/
theorem check_7 : (checkComm (commOf 147) && checkInv 147) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 148 hold. -/
theorem check_8 : (checkComm (commOf 148) && checkInv 148) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 149 hold. -/
theorem check_9 : (checkComm (commOf 149) && checkInv 149) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 150 hold. -/
theorem check_10 : (checkComm (commOf 150) && checkInv 150) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 151 hold. -/
theorem check_11 : (checkComm (commOf 151) && checkInv 151) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 152 hold. -/
theorem check_12 : (checkComm (commOf 152) && checkInv 152) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 153 hold. -/
theorem check_13 : (checkComm (commOf 153) && checkInv 153) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 154 hold. -/
theorem check_14 : (checkComm (commOf 154) && checkInv 154) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 155 hold. -/
theorem check_15 : (checkComm (commOf 155) && checkInv 155) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 156 hold. -/
theorem check_16 : (checkComm (commOf 156) && checkInv 156) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 157 hold. -/
theorem check_17 : (checkComm (commOf 157) && checkInv 157) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 158 hold. -/
theorem check_18 : (checkComm (commOf 158) && checkInv 158) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 159 hold. -/
theorem check_19 : (checkComm (commOf 159) && checkInv 159) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 140 to 159 hold. -/
theorem check : ∀ i < 20, (checkComm (commOf (20 * 7 + i)) && checkInv (20 * 7 + i)) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Comm7
