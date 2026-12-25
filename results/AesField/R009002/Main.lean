import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank
import Catalogue.Properties.AesField

/-! Over the field `K` with two elements, multiplication in the AES field
`K[y]/(y^8 + y^4 + y^3 + y + 1)` has tensor rank at least `15`. The polynomial is irreducible, so
the algebra is a field of dimension `8` over `K`, and a simple algebra of dimension `n` has
multiplication rank at least `2 n - 1` by the Alder–Strassen bound. -/

namespace AesField.R009002

open OpenTanuki Catalogue Module

/-- Over the field with two elements, multiplication in the AES field, a field of
dimension `8` with the basis `1, y, …, y^7`, has tensor rank at least `2 · 8 - 1 = 15`. -/
theorem main :
    haveI := Module.Finite.of_basis AesField.basis
    15 ≤ bilinearRank aesFieldMultiplication := by
  have := Module.Finite.of_basis AesField.basis
  have : IsSimpleRing AesField := AesField.isSimple
  have h := algebraRank_alderStrassen_simple (ZMod 2) AesField
  rw [finrank_eq_of_basis AesField.basis] at h
  exact h

end AesField.R009002
