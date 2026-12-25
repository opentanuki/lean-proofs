import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.ExteriorAlgebras

/-! Over every field `F`, multiplication in the exterior algebra `Λ(F^n)` has tensor rank at least
`2 · 2 ^ n - 1`. The algebra is local of dimension `2 ^ n`, so it has exactly one maximal two-sided
ideal, and the Alder-Strassen theorem bounds the rank by `2 n - 1` for an associative algebra of
dimension `n` with one maximal two-sided ideal. -/

namespace ExteriorAlgebras.R008022

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the exterior algebra `Λ(F^n)` has tensor rank at least
`2 · 2 ^ n - 1`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    2 * (2 ^ n) - 1 ≤ bilinearRank (exteriorProduct n F) := by
  have : IsLocalRing (ExteriorAlgebras n F) := Catalogue.ExteriorAlgebras.isLocal n F
  have h := algebraRank_alderStrassen_local F (ExteriorAlgebras n F)
  rw [finrank_eq_of_basis (Catalogue.ExteriorAlgebras.basis n F)] at h
  exact h

end ExteriorAlgebras.R008022
