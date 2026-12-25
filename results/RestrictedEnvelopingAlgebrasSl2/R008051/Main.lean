import OpenTanuki.Algebra.NaiveBounds
import Catalogue.RestrictedEnvelopingAlgebrasSl2

/-! Over every field `F` of characteristic `p`, the commutator `x y - y x` of the restricted
enveloping algebra `u(𝔰𝔩₂)` over `F` has tensor rank at most `p ^ 6`: one product for each pair of
basis elements of the algebra, which has dimension `p ^ 3`. -/

namespace RestrictedEnvelopingAlgebrasSl2.R008051

open OpenTanuki Catalogue Module

/-- Over every field `F` of characteristic `p`, the commutator `x y - y x` of the restricted
enveloping algebra `u(𝔰𝔩₂)` over `F` has tensor rank at most `p ^ 6`. -/
theorem main (p : ℕ) (F : Type*) [Field F] [CharP F p] :
    bilinearRank (restrictedSl2EnvelopingCommutator p F) ≤ (p ^ 3) * (p ^ 3) := by
  have h := bilinearRank_le_finrank_mul_finrank (restrictedSl2EnvelopingCommutator p F)
  rw [finrank_eq_of_basis (Catalogue.RestrictedEnvelopingAlgebrasSl2.basis p F)] at h
  exact h

end RestrictedEnvelopingAlgebrasSl2.R008051
