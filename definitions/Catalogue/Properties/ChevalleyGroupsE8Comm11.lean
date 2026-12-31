import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The commutator relations and the inverses of the root elements 220 to 239 of type
$E_8$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Comm11

open Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The commutator relation and the inverse of the root element 220 hold. -/
theorem check_0 : (checkComm (commOf 220) && checkInv 220) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 221 hold. -/
theorem check_1 : (checkComm (commOf 221) && checkInv 221) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 222 hold. -/
theorem check_2 : (checkComm (commOf 222) && checkInv 222) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 223 hold. -/
theorem check_3 : (checkComm (commOf 223) && checkInv 223) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 224 hold. -/
theorem check_4 : (checkComm (commOf 224) && checkInv 224) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 225 hold. -/
theorem check_5 : (checkComm (commOf 225) && checkInv 225) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 226 hold. -/
theorem check_6 : (checkComm (commOf 226) && checkInv 226) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 227 hold. -/
theorem check_7 : (checkComm (commOf 227) && checkInv 227) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 228 hold. -/
theorem check_8 : (checkComm (commOf 228) && checkInv 228) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 229 hold. -/
theorem check_9 : (checkComm (commOf 229) && checkInv 229) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 230 hold. -/
theorem check_10 : (checkComm (commOf 230) && checkInv 230) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 231 hold. -/
theorem check_11 : (checkComm (commOf 231) && checkInv 231) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 232 hold. -/
theorem check_12 : (checkComm (commOf 232) && checkInv 232) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 233 hold. -/
theorem check_13 : (checkComm (commOf 233) && checkInv 233) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 234 hold. -/
theorem check_14 : (checkComm (commOf 234) && checkInv 234) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 235 hold. -/
theorem check_15 : (checkComm (commOf 235) && checkInv 235) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 236 hold. -/
theorem check_16 : (checkComm (commOf 236) && checkInv 236) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 237 hold. -/
theorem check_17 : (checkComm (commOf 237) && checkInv 237) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 238 hold. -/
theorem check_18 : (checkComm (commOf 238) && checkInv 238) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 239 hold. -/
theorem check_19 : (checkComm (commOf 239) && checkInv 239) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 220 to 239 hold. -/
theorem check : ∀ i < 20, (checkComm (commOf (20 * 11 + i)) && checkInv (20 * 11 + i)) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Comm11
