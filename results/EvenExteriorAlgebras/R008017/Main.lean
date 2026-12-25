import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.EvenExteriorAlgebras

/-! Over every field `F`, multiplication in the even exterior algebra `Λ^even(F^n)` has tensor rank
at least `2 · 2 ^ (n - 1) - 1`. The algebra is local of dimension `2 ^ (n - 1)`, so it has exactly
one maximal two-sided ideal, and the Alder-Strassen theorem bounds the rank by `2 n - 1` for an
associative algebra of dimension `n` with one maximal two-sided ideal. -/

namespace EvenExteriorAlgebras.R008017

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the even exterior algebra `Λ^even(F^n)` has tensor rank
at least `2 · 2 ^ (n - 1) - 1`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    2 * (2 ^ (n - 1)) - 1 ≤ bilinearRank (evenExteriorProduct n F) := by
  have : IsLocalRing (EvenExteriorAlgebras n F) := Catalogue.EvenExteriorAlgebras.isLocal n F
  have h := algebraRank_alderStrassen_local F (EvenExteriorAlgebras n F)
  rw [finrank_eq_of_basis (Catalogue.EvenExteriorAlgebras.basis n F)] at h
  exact h

end EvenExteriorAlgebras.R008017
