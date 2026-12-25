import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.RestrictedEnvelopingAlgebrasHeisenberg

/-! Over every field `F` of characteristic `p`, multiplication in the restricted enveloping algebra
`u(𝔥_{2m+1})` over `F` has tensor rank at least `p ^ (2 * m + 1)`. The algebra is unital of
dimension `p ^ (2 m + 1)`, so every element is the product of the identity with itself, and the
values of multiplication span the whole algebra. -/

namespace RestrictedEnvelopingAlgebrasHeisenberg.R008046

open OpenTanuki Catalogue Module

/-- Over every field `F` of characteristic `p`, multiplication in the restricted enveloping algebra
`u(𝔥_{2m+1})` over `F` has tensor rank at least `p ^ (2 * m + 1)`. -/
theorem main (m p : ℕ) (F : Type*) [Field F] [CharP F p] (hp : 0 < p) :
    p ^ (2 * m + 1) ≤ bilinearRank (restrictedHeisenbergEnvelopingMultiplication m p F) := by
  have h := finrank_le_algebraRank_of_isUnital
    (F := F) (Catalogue.RestrictedEnvelopingAlgebrasHeisenberg.isUnital m hp F)
  rw [finrank_eq_of_basis (Catalogue.RestrictedEnvelopingAlgebrasHeisenberg.basis m p F)] at h
  exact h

end RestrictedEnvelopingAlgebrasHeisenberg.R008046
