import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank
import Catalogue.Properties.GhashField

/-! Over the field `K` with two elements, multiplication in the GHASH field
`K[y]/(y^128 + y^7 + y^2 + y + 1)` has tensor rank at least `255`. The polynomial is irreducible,
so the algebra is a field of dimension `128` over `K`, and a simple algebra of dimension `n` has
multiplication rank at least `2 n - 1` by the Alder–Strassen bound. -/

namespace GhashField.R009036

open OpenTanuki Catalogue Module

/-- Over the field with two elements, multiplication in the GHASH field, a field of
dimension `128`, has tensor rank at least `2 · 128 - 1 = 255`. -/
theorem main :
    haveI := Module.Finite.of_basis GhashField.basis
    255 ≤ bilinearRank ghashFieldMultiplication := by
  have := Module.Finite.of_basis GhashField.basis
  have : IsSimpleRing (GhashField) := GhashField.isSimple
  have h := algebraRank_alderStrassen_simple (ZMod 2) (GhashField)
  rw [finrank_eq_of_basis GhashField.basis] at h
  exact h

end GhashField.R009036
