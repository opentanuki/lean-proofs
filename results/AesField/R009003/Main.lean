import OpenTanuki.Algebra.NaiveBounds
import Catalogue.AesField

/-! Over the field `K` with two elements, multiplication in the AES field
`K[y]/(y^8 + y^4 + y^3 + y + 1)` has tensor rank at most `64`. Expanding both factors in the
basis `1, y, …, y^7` writes the product with one multiplication for each pair of basis
elements. -/

namespace AesField.R009003

open OpenTanuki Catalogue Module

/-- Over the field with two elements, multiplication in the AES field, of dimension
`8`, has tensor rank at most `8 · 8 = 64`. -/
theorem main :
    haveI := Module.Finite.of_basis AesField.basis
    bilinearRank aesFieldMultiplication ≤ 64 := by
  have := Module.Finite.of_basis AesField.basis
  have h := algebraRank_le_finrank_mul_finrank (R := ZMod 2) (A := AesField)
  rw [finrank_eq_of_basis AesField.basis] at h
  exact h

end AesField.R009003
