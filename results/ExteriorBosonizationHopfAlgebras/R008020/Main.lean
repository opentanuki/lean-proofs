import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ExteriorBosonizationHopfAlgebras

/-! Over every field `F`, multiplication in the Hopf algebra `E(n)` over `F` has tensor rank at most
`4 ^ (n + 1)`: one product for each pair of basis elements of the algebra, which has dimension
`2 ^ (n + 1)`. -/

namespace ExteriorBosonizationHopfAlgebras.R008020

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Hopf algebra `E(n)` over `F` has tensor rank at most
`4 ^ (n + 1)`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (exteriorBosonizationMultiplication n F) ≤ (2 ^ (n + 1)) * (2 ^ (n + 1)) := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := ExteriorBosonizationHopfAlgebras n F)
  rw [finrank_eq_of_basis (Catalogue.ExteriorBosonizationHopfAlgebras.basis n F)] at h
  exact h

end ExteriorBosonizationHopfAlgebras.R008020
