import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.GhashField

/-! Over the field `K` with two elements, multiplication in the GHASH field
`K[y]/(y^128 + y^7 + y^2 + y + 1)` has tensor rank at most `16384`: expanding both factors in the
basis `1, y, …, y^127` writes the product with one multiplication for each pair of basis elements. -/

namespace GhashField.R009037

open OpenTanuki Catalogue Module

/-- Over the field with two elements, multiplication in the GHASH field, of dimension
`128`, has tensor rank at most `128 · 128 = 16384`. -/
theorem main :
    haveI := Module.Finite.of_basis GhashField.basis
    bilinearRank ghashFieldMultiplication ≤ 16384 := by
  have := Module.Finite.of_basis GhashField.basis
  have h := algebraRank_le_finrank_mul_finrank (R := ZMod 2) (A := GhashField)
  rw [finrank_eq_of_basis GhashField.basis] at h
  exact h

end GhashField.R009037
