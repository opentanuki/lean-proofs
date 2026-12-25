import OpenTanuki.Algebra.NaiveBounds
import Catalogue.CurrentHeisenbergLieAlgebras

/-! Over every field `F`, the Lie bracket of the current Heisenberg Lie algebra
`𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` has tensor rank at most `(4 m + 2)²`: expanding both factors in the
basis of size `4 m + 2` writes the product with one multiplication for each pair of basis elements. -/

namespace CurrentHeisenbergLieAlgebras.R009018

open OpenTanuki Catalogue Module

/-- Over every field `F`, the bracket of `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` has tensor rank at
most `(4 m + 2)²`. -/
theorem main (m : ℕ) (F : Type*) [Field F] :
    bilinearRank (currentHeisenbergLieBracket m F) ≤ (4 * m + 2) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := CurrentHeisenbergLieAlgebras m F)
  rw [finrank_eq_of_basis (CurrentHeisenbergLieAlgebras.basis m F), ← pow_two] at h
  exact h

end CurrentHeisenbergLieAlgebras.R009018
