import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.ExteriorBosonizationHopfAlgebras

/-! Over every field `F`, multiplication in the Hopf algebra `E(n)` over `F` has tensor rank at
least `2 ^ (n + 1)`. The algebra is unital of dimension `2 ^ (n + 1)`, so every element is the
product of the identity with itself, and the values of multiplication span the whole algebra. -/

namespace ExteriorBosonizationHopfAlgebras.R008019

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Hopf algebra `E(n)` over `F` has tensor rank at
least `2 ^ (n + 1)`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    2 ^ (n + 1) ≤ bilinearRank (exteriorBosonizationMultiplication n F) := by
  have h := finrank_le_algebraRank_of_isUnital
    (F := F) (Catalogue.ExteriorBosonizationHopfAlgebras.isUnital n F)
  rw [finrank_eq_of_basis (Catalogue.ExteriorBosonizationHopfAlgebras.basis n F)] at h
  exact h

end ExteriorBosonizationHopfAlgebras.R008019
