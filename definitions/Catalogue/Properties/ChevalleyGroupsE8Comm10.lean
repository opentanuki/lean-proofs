import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The commutator relations and the inverses of the root elements 200 to 219 of type
$E_8$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Comm10

open Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The commutator relation and the inverse of the root element 200 hold. -/
theorem check_0 : (checkComm (commOf 200) && checkInv 200) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 201 hold. -/
theorem check_1 : (checkComm (commOf 201) && checkInv 201) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 202 hold. -/
theorem check_2 : (checkComm (commOf 202) && checkInv 202) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 203 hold. -/
theorem check_3 : (checkComm (commOf 203) && checkInv 203) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 204 hold. -/
theorem check_4 : (checkComm (commOf 204) && checkInv 204) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 205 hold. -/
theorem check_5 : (checkComm (commOf 205) && checkInv 205) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 206 hold. -/
theorem check_6 : (checkComm (commOf 206) && checkInv 206) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 207 hold. -/
theorem check_7 : (checkComm (commOf 207) && checkInv 207) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 208 hold. -/
theorem check_8 : (checkComm (commOf 208) && checkInv 208) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 209 hold. -/
theorem check_9 : (checkComm (commOf 209) && checkInv 209) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 210 hold. -/
theorem check_10 : (checkComm (commOf 210) && checkInv 210) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 211 hold. -/
theorem check_11 : (checkComm (commOf 211) && checkInv 211) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 212 hold. -/
theorem check_12 : (checkComm (commOf 212) && checkInv 212) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 213 hold. -/
theorem check_13 : (checkComm (commOf 213) && checkInv 213) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 214 hold. -/
theorem check_14 : (checkComm (commOf 214) && checkInv 214) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 215 hold. -/
theorem check_15 : (checkComm (commOf 215) && checkInv 215) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 216 hold. -/
theorem check_16 : (checkComm (commOf 216) && checkInv 216) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 217 hold. -/
theorem check_17 : (checkComm (commOf 217) && checkInv 217) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 218 hold. -/
theorem check_18 : (checkComm (commOf 218) && checkInv 218) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 219 hold. -/
theorem check_19 : (checkComm (commOf 219) && checkInv 219) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 200 to 219 hold. -/
theorem check : ∀ i < 20, (checkComm (commOf (20 * 10 + i)) && checkInv (20 * 10 + i)) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Comm10
