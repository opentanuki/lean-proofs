import Catalogue.Properties.ChevalleyGroupsE8Tables

/-! The commutator relations and the inverses of the root elements 160 to 179 of type
$E_8$, checked on every basis vector. -/

namespace Catalogue.Properties.ChevalleyGroupsE8Comm8

open Catalogue.Properties.ChevalleyGroupsE8Tables

/-- The commutator relation and the inverse of the root element 160 hold. -/
theorem check_0 : (checkComm (commOf 160) && checkInv 160) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 161 hold. -/
theorem check_1 : (checkComm (commOf 161) && checkInv 161) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 162 hold. -/
theorem check_2 : (checkComm (commOf 162) && checkInv 162) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 163 hold. -/
theorem check_3 : (checkComm (commOf 163) && checkInv 163) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 164 hold. -/
theorem check_4 : (checkComm (commOf 164) && checkInv 164) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 165 hold. -/
theorem check_5 : (checkComm (commOf 165) && checkInv 165) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 166 hold. -/
theorem check_6 : (checkComm (commOf 166) && checkInv 166) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 167 hold. -/
theorem check_7 : (checkComm (commOf 167) && checkInv 167) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 168 hold. -/
theorem check_8 : (checkComm (commOf 168) && checkInv 168) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 169 hold. -/
theorem check_9 : (checkComm (commOf 169) && checkInv 169) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 170 hold. -/
theorem check_10 : (checkComm (commOf 170) && checkInv 170) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 171 hold. -/
theorem check_11 : (checkComm (commOf 171) && checkInv 171) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 172 hold. -/
theorem check_12 : (checkComm (commOf 172) && checkInv 172) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 173 hold. -/
theorem check_13 : (checkComm (commOf 173) && checkInv 173) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 174 hold. -/
theorem check_14 : (checkComm (commOf 174) && checkInv 174) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 175 hold. -/
theorem check_15 : (checkComm (commOf 175) && checkInv 175) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 176 hold. -/
theorem check_16 : (checkComm (commOf 176) && checkInv 176) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 177 hold. -/
theorem check_17 : (checkComm (commOf 177) && checkInv 177) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 178 hold. -/
theorem check_18 : (checkComm (commOf 178) && checkInv 178) = true := by decide +kernel

/-- The commutator relation and the inverse of the root element 179 hold. -/
theorem check_19 : (checkComm (commOf 179) && checkInv 179) = true := by decide +kernel

/-- The commutator relations and the inverses of the roots 160 to 179 hold. -/
theorem check : ∀ i < 20, (checkComm (commOf (20 * 8 + i)) && checkInv (20 * 8 + i)) = true := by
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

end Catalogue.Properties.ChevalleyGroupsE8Comm8
