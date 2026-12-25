import OpenTanuki.Algebra.NaiveBounds
import Catalogue.AesColumnRing

/-! Over the field `K` with two elements, multiplication in the AES column ring
`F[x]/(x^4 + 1)`, where `F` is the AES field, has tensor rank at most `1024`. The ring has the
basis `y^a x^b` of size `32` over `K`, and expanding both factors in it writes the product with
one multiplication for each pair of basis elements. -/

namespace AesColumnRing.R009001

open OpenTanuki Catalogue Module

/-- Over the field with two elements, multiplication in the AES column ring, of
dimension `32`, has tensor rank at most `32 · 32 = 1024`. -/
theorem main :
    haveI := Module.Finite.of_basis AesColumnRing.basis
    bilinearRank aesColumnRingMultiplication ≤ 1024 := by
  have := Module.Finite.of_basis AesColumnRing.basis
  have h := algebraRank_le_finrank_mul_finrank (R := ZMod 2) (A := AesColumnRing)
  rw [finrank_eq_of_basis AesColumnRing.basis] at h
  exact h

end AesColumnRing.R009001
