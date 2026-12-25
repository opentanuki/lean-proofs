import OpenTanuki.Algebra.NaiveBounds
import Catalogue.RestrictedEnvelopingAlgebrasHeisenberg

/-! Over every field `F` of characteristic `p`, the commutator `x y - y x` of the restricted
enveloping algebra `u(𝔥_{2m+1})` over `F` has tensor rank at most `p ^ (4 m + 2)`: one product for
each pair of basis elements of the algebra, which has dimension `p ^ (2 m + 1)`. -/

namespace RestrictedEnvelopingAlgebrasHeisenberg.R008048

open OpenTanuki Catalogue Module

/-- Over every field `F` of characteristic `p`, the commutator `x y - y x` of the restricted
enveloping algebra `u(𝔥_{2m+1})` over `F` has tensor rank at most `p ^ (4 m + 2)`. -/
theorem main (m p : ℕ) (F : Type*) [Field F] [CharP F p] :
    bilinearRank (restrictedHeisenbergEnvelopingCommutator m p F) ≤
      (p ^ (2 * m + 1)) * (p ^ (2 * m + 1)) := by
  have h := bilinearRank_le_finrank_mul_finrank (restrictedHeisenbergEnvelopingCommutator m p F)
  rw [finrank_eq_of_basis (Catalogue.RestrictedEnvelopingAlgebrasHeisenberg.basis m p F)] at h
  exact h

end RestrictedEnvelopingAlgebrasHeisenberg.R008048
