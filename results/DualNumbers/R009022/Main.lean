import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank
import Catalogue.Properties.DualNumbers

/-! Over every field `F`, multiplication of the dual numbers `F[ε]/(ε^2)` has tensor rank
at least `3`. The dual numbers are a local algebra of dimension `2`, whose only maximal ideal is
spanned by `ε`, and a local algebra of dimension `n` has multiplication rank at least `2 n - 1`
by the Alder–Strassen bound. -/

namespace DualNumbers.R009022

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[ε]/(ε^2)`, a local algebra of dimension
`2`, has tensor rank at least `3`. -/
theorem main (F : Type*) [Field F] :
    haveI := Module.Finite.of_basis (DualNumbers.basis F)
    3 ≤ bilinearRank (dualNumberMultiplication F) := by
  have := Module.Finite.of_basis (DualNumbers.basis F)
  have : IsLocalRing (DualNumbers F) := DualNumbers.isLocal F
  have h := algebraRank_alderStrassen_local F (DualNumbers F)
  rw [finrank_eq_of_basis (DualNumbers.basis F)] at h
  exact h

end DualNumbers.R009022
