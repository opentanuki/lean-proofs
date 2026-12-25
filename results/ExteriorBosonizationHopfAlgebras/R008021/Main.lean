import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ExteriorBosonizationHopfAlgebras

/-! Over every field `F`, the commutator `x y - y x` of the Hopf algebra `E(n)` over `F` has tensor
rank at most `4 ^ (n + 1)`: one product for each pair of basis elements of the algebra, which has
dimension `2 ^ (n + 1)`. -/

namespace ExteriorBosonizationHopfAlgebras.R008021

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `x y - y x` of the Hopf algebra `E(n)` over `F` has tensor
rank at most `4 ^ (n + 1)`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (exteriorBosonizationCommutator n F) ≤ (2 ^ (n + 1)) * (2 ^ (n + 1)) := by
  have h := bilinearRank_le_finrank_mul_finrank (exteriorBosonizationCommutator n F)
  rw [finrank_eq_of_basis (Catalogue.ExteriorBosonizationHopfAlgebras.basis n F)] at h
  exact h

end ExteriorBosonizationHopfAlgebras.R008021
