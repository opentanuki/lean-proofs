import Catalogue.Properties.FischerGroupFi24Encoding
import Catalogue.Properties.FischerGroupFi24CubeB
import Catalogue.Properties.FischerGroupFi24PowerAB29
import Catalogue.Properties.FischerGroupFi24Noncommuting

/-! The relations of the standard generators `a` and `b` of `Fi_24'`, from the products of
`781 × 781` matrices over `𝔽_3` checked in the bitsliced representation of
`Catalogue.Properties.BitslicedTernaryMatrices`, one product in each kernel check.

* `a^2 = 1`, and `b^3 = 1` through the stored value of `b^2`.
* `(ab)^{29} = 1`, through the stored values of `ab` and of its powers with the exponents `2`, `3`,
  `6`, `7`, `14`, `28`, each the product of earlier values.
* The entries `(0, 0)` of `ab` and `ba` differ, so `ab ≠ ba`. -/

namespace Catalogue.Properties.FischerGroupFi24Relations

open Catalogue.Properties.UnprovedSimpleGroups Catalogue.Properties.BitslicedTernaryMatrices
open Catalogue.FischerGroupFi24 (a b)
open Catalogue.Properties.FischerGroupFi24Generators (A B valid_A valid_B dim_pos)
open Catalogue.Properties.FischerGroupFi24SquareB (B2 valid_B2)
open Catalogue.Properties.FischerGroupFi24ProductAB (AB valid_AB)
open Catalogue.Properties.FischerGroupFi24PowerAB2 (P2 valid_P2)
open Catalogue.Properties.FischerGroupFi24PowerAB3 (P3 valid_P3)
open Catalogue.Properties.FischerGroupFi24PowerAB6 (P6 valid_P6)
open Catalogue.Properties.FischerGroupFi24PowerAB7 (P7 valid_P7)
open Catalogue.Properties.FischerGroupFi24PowerAB14 (P14 valid_P14)
open Catalogue.Properties.FischerGroupFi24PowerAB28 (P28 valid_P28)
open Catalogue.Properties.FischerGroupFi24Encoding (toMat_A toMat_B)

/-- The standard generator `a` of `Fi_24'` satisfies `a^2 = 1`. -/
theorem a_sq : a ^ 2 = 1 := by
  rw [sq, ← toMat_A, ← toMat_mul dim_pos valid_A valid_A, Catalogue.Properties.FischerGroupFi24Generators.chk_aa, toMat_one]

/-- The stored `B2` represents `b^2`. -/
theorem toMat_B2 : toMat 781 B2 = b ^ 2 := by
  rw [← Catalogue.Properties.FischerGroupFi24SquareB.chk, toMat_mul dim_pos valid_B valid_B, toMat_B, sq]

/-- The standard generator `b` of `Fi_24'` satisfies `b^3 = 1`. -/
theorem b_cube : b ^ 3 = 1 := by
  rw [pow_succ, ← toMat_B2, ← toMat_B, ← toMat_mul dim_pos valid_B2 valid_B, Catalogue.Properties.FischerGroupFi24CubeB.chk,
    toMat_one]

/-- The stored `AB` represents `ab`. -/
theorem toMat_AB : toMat 781 AB = a * b := by
  rw [← Catalogue.Properties.FischerGroupFi24ProductAB.chk, toMat_mul dim_pos valid_A valid_B, toMat_A, toMat_B]

/-- The stored `P2` represents `(ab)^2`. -/
theorem toMat_P2 : toMat 781 P2 = (a * b) ^ 2 := by
  rw [← Catalogue.Properties.FischerGroupFi24PowerAB2.chk, toMat_mul dim_pos valid_AB valid_AB, toMat_AB, sq]

/-- The stored `P3` represents `(ab)^3`. -/
theorem toMat_P3 : toMat 781 P3 = (a * b) ^ 3 := by
  rw [← Catalogue.Properties.FischerGroupFi24PowerAB3.chk, toMat_mul dim_pos valid_P2 valid_AB, toMat_P2, toMat_AB, ← pow_succ]

/-- The stored `P6` represents `(ab)^6`. -/
theorem toMat_P6 : toMat 781 P6 = (a * b) ^ 6 := by
  rw [← Catalogue.Properties.FischerGroupFi24PowerAB6.chk, toMat_mul dim_pos valid_P3 valid_P3, toMat_P3, ← pow_add]

/-- The stored `P7` represents `(ab)^7`. -/
theorem toMat_P7 : toMat 781 P7 = (a * b) ^ 7 := by
  rw [← Catalogue.Properties.FischerGroupFi24PowerAB7.chk, toMat_mul dim_pos valid_P6 valid_AB, toMat_P6, toMat_AB, ← pow_succ]

/-- The stored `P14` represents `(ab)^{14}`. -/
theorem toMat_P14 : toMat 781 P14 = (a * b) ^ 14 := by
  rw [← Catalogue.Properties.FischerGroupFi24PowerAB14.chk, toMat_mul dim_pos valid_P7 valid_P7, toMat_P7, ← pow_add]

/-- The stored `P28` represents `(ab)^{28}`. -/
theorem toMat_P28 : toMat 781 P28 = (a * b) ^ 28 := by
  rw [← Catalogue.Properties.FischerGroupFi24PowerAB28.chk, toMat_mul dim_pos valid_P14 valid_P14, toMat_P14, ← pow_add]

/-- The standard generators of `Fi_24'` satisfy `(ab)^{29} = 1`. -/
theorem ab_pow_29 : (a * b) ^ 29 = 1 := by
  rw [pow_succ, ← toMat_P28, ← toMat_AB, ← toMat_mul dim_pos valid_P28 valid_AB,
    Catalogue.Properties.FischerGroupFi24PowerAB29.chk, toMat_one]

/-- The standard generators of `Fi_24'` do not commute. -/
theorem mul_ne : a * b ≠ b * a := by
  intro h
  apply Catalogue.Properties.FischerGroupFi24Noncommuting.chk
  rw [toMat_AB, toMat_mul dim_pos valid_B valid_A, toMat_A, toMat_B, h]

end Catalogue.Properties.FischerGroupFi24Relations
