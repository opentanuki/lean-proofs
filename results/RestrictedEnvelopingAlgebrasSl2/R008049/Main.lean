import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.RestrictedEnvelopingAlgebrasSl2

/-! Over every field `F` of characteristic `p`, multiplication in the restricted enveloping algebra
`u(𝔰𝔩₂)` over `F` has tensor rank at least `p ^ 3`. The algebra is unital of dimension `p ^ 3`, so
every element is the product of the identity with itself, and the values of multiplication span the
whole algebra. -/

namespace RestrictedEnvelopingAlgebrasSl2.R008049

open OpenTanuki Catalogue Module

/-- Over every field `F` of characteristic `p`, multiplication in the restricted enveloping algebra
`u(𝔰𝔩₂)` over `F` has tensor rank at least `p ^ 3`. -/
theorem main (p : ℕ) (F : Type*) [Field F] [CharP F p] (hp : 0 < p) :
    p ^ 3 ≤ bilinearRank (restrictedSl2EnvelopingMultiplication p F) := by
  have h := finrank_le_algebraRank_of_isUnital
    (F := F) (Catalogue.RestrictedEnvelopingAlgebrasSl2.isUnital hp F)
  rw [finrank_eq_of_basis (Catalogue.RestrictedEnvelopingAlgebrasSl2.basis p F)] at h
  exact h

end RestrictedEnvelopingAlgebrasSl2.R008049
