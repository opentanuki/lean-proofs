import Catalogue.FischerGroupFi24
import Catalogue.Properties.FischerGroupFi24Generators

/-! The pairs `A` and `B` of `Catalogue.Properties.FischerGroupFi24Generators` represent the
standard generators `a` and `b` of `Fi_24'`: the bits of each of their rows match the base-`3` digits
of the rows of the definition, checked in blocks of rows. -/

namespace Catalogue.Properties.FischerGroupFi24Encoding

open Catalogue.Properties.UnprovedSimpleGroups Catalogue.Properties.BitslicedTernaryMatrices
open Catalogue.FischerGroupFi24 (a b aRows bRows)
open Catalogue.Properties.FischerGroupFi24Generators (A B)

/-- The rows `0` to `99` of `A` match the base-`3` rows of `a`. -/
theorem rows_A_0 : rowsMatch 781 A aRows 0 100 = true := by
  decide +kernel

/-- The rows `100` to `199` of `A` match the base-`3` rows of `a`. -/
theorem rows_A_1 : rowsMatch 781 A aRows 100 100 = true := by
  decide +kernel

/-- The rows `200` to `299` of `A` match the base-`3` rows of `a`. -/
theorem rows_A_2 : rowsMatch 781 A aRows 200 100 = true := by
  decide +kernel

/-- The rows `300` to `399` of `A` match the base-`3` rows of `a`. -/
theorem rows_A_3 : rowsMatch 781 A aRows 300 100 = true := by
  decide +kernel

/-- The rows `400` to `499` of `A` match the base-`3` rows of `a`. -/
theorem rows_A_4 : rowsMatch 781 A aRows 400 100 = true := by
  decide +kernel

/-- The rows `500` to `599` of `A` match the base-`3` rows of `a`. -/
theorem rows_A_5 : rowsMatch 781 A aRows 500 100 = true := by
  decide +kernel

/-- The rows `600` to `699` of `A` match the base-`3` rows of `a`. -/
theorem rows_A_6 : rowsMatch 781 A aRows 600 100 = true := by
  decide +kernel

/-- The rows `700` to `780` of `A` match the base-`3` rows of `a`. -/
theorem rows_A_7 : rowsMatch 781 A aRows 700 81 = true := by
  decide +kernel

/-- The pair `A` represents the standard generator `a` of `Fi_24'`. -/
theorem toMat_A : toMat 781 A = a := by
  apply toMat_eq_of_rowsMatch
  have h0 := rowsMatch_add 781 A aRows 0 100 681
  have h1 := rowsMatch_add 781 A aRows 100 100 581
  have h2 := rowsMatch_add 781 A aRows 200 100 481
  have h3 := rowsMatch_add 781 A aRows 300 100 381
  have h4 := rowsMatch_add 781 A aRows 400 100 281
  have h5 := rowsMatch_add 781 A aRows 500 100 181
  have h6 := rowsMatch_add 781 A aRows 600 100 81
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
  rw [h0, h1, h2, h3, h4, h5, h6, rows_A_0, rows_A_1, rows_A_2, rows_A_3, rows_A_4, rows_A_5, rows_A_6, rows_A_7]
  rfl

/-- The rows `0` to `99` of `B` match the base-`3` rows of `b`. -/
theorem rows_B_0 : rowsMatch 781 B bRows 0 100 = true := by
  decide +kernel

/-- The rows `100` to `199` of `B` match the base-`3` rows of `b`. -/
theorem rows_B_1 : rowsMatch 781 B bRows 100 100 = true := by
  decide +kernel

/-- The rows `200` to `299` of `B` match the base-`3` rows of `b`. -/
theorem rows_B_2 : rowsMatch 781 B bRows 200 100 = true := by
  decide +kernel

/-- The rows `300` to `399` of `B` match the base-`3` rows of `b`. -/
theorem rows_B_3 : rowsMatch 781 B bRows 300 100 = true := by
  decide +kernel

/-- The rows `400` to `499` of `B` match the base-`3` rows of `b`. -/
theorem rows_B_4 : rowsMatch 781 B bRows 400 100 = true := by
  decide +kernel

/-- The rows `500` to `599` of `B` match the base-`3` rows of `b`. -/
theorem rows_B_5 : rowsMatch 781 B bRows 500 100 = true := by
  decide +kernel

/-- The rows `600` to `699` of `B` match the base-`3` rows of `b`. -/
theorem rows_B_6 : rowsMatch 781 B bRows 600 100 = true := by
  decide +kernel

/-- The rows `700` to `780` of `B` match the base-`3` rows of `b`. -/
theorem rows_B_7 : rowsMatch 781 B bRows 700 81 = true := by
  decide +kernel

/-- The pair `B` represents the standard generator `b` of `Fi_24'`. -/
theorem toMat_B : toMat 781 B = b := by
  apply toMat_eq_of_rowsMatch
  have h0 := rowsMatch_add 781 B bRows 0 100 681
  have h1 := rowsMatch_add 781 B bRows 100 100 581
  have h2 := rowsMatch_add 781 B bRows 200 100 481
  have h3 := rowsMatch_add 781 B bRows 300 100 381
  have h4 := rowsMatch_add 781 B bRows 400 100 281
  have h5 := rowsMatch_add 781 B bRows 500 100 181
  have h6 := rowsMatch_add 781 B bRows 600 100 81
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
  rw [h0, h1, h2, h3, h4, h5, h6, rows_B_0, rows_B_1, rows_B_2, rows_B_3, rows_B_4, rows_B_5, rows_B_6, rows_B_7]
  rfl

end Catalogue.Properties.FischerGroupFi24Encoding
