import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The commutator relations and the inverses of the root elements 180 to 199 of type
$E_8$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Comm9

open Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The commutator relation and the inverse of the root element 180 hold. -/
theorem check_0 : (checkComm (commOf 180) && checkInv 180) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 181 hold. -/
theorem check_1 : (checkComm (commOf 181) && checkInv 181) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 182 hold. -/
theorem check_2 : (checkComm (commOf 182) && checkInv 182) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 183 hold. -/
theorem check_3 : (checkComm (commOf 183) && checkInv 183) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 184 hold. -/
theorem check_4 : (checkComm (commOf 184) && checkInv 184) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 185 hold. -/
theorem check_5 : (checkComm (commOf 185) && checkInv 185) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 186 hold. -/
theorem check_6 : (checkComm (commOf 186) && checkInv 186) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 187 hold. -/
theorem check_7 : (checkComm (commOf 187) && checkInv 187) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 188 hold. -/
theorem check_8 : (checkComm (commOf 188) && checkInv 188) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 189 hold. -/
theorem check_9 : (checkComm (commOf 189) && checkInv 189) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 190 hold. -/
theorem check_10 : (checkComm (commOf 190) && checkInv 190) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 191 hold. -/
theorem check_11 : (checkComm (commOf 191) && checkInv 191) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 192 hold. -/
theorem check_12 : (checkComm (commOf 192) && checkInv 192) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 193 hold. -/
theorem check_13 : (checkComm (commOf 193) && checkInv 193) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 194 hold. -/
theorem check_14 : (checkComm (commOf 194) && checkInv 194) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 195 hold. -/
theorem check_15 : (checkComm (commOf 195) && checkInv 195) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 196 hold. -/
theorem check_16 : (checkComm (commOf 196) && checkInv 196) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 197 hold. -/
theorem check_17 : (checkComm (commOf 197) && checkInv 197) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 198 hold. -/
theorem check_18 : (checkComm (commOf 198) && checkInv 198) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 199 hold. -/
theorem check_19 : (checkComm (commOf 199) && checkInv 199) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 180 to 199 hold. -/
theorem check : ∀ i < 20, (checkComm (commOf (20 * 9 + i)) && checkInv (20 * 9 + i)) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Comm9
