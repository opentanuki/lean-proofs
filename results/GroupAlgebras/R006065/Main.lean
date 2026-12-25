import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.GroupAlgebras

/-! Over every nonzero commutative ring, multiplication in `R[G]`, for the extraspecial group `G` of
order `p^(2m+1)` and exponent `p`, has tensor rank at most `p^(4m+2)`. One product suffices for each
of the `p^(4m+2)` pairs of basis elements. -/

namespace GroupAlgebras.R006065

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, multiplication in `R[G]` has tensor rank at most `p^(4m+2)`. -/
theorem main (p m : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hm : 0 < m) (R : Type*) [CommRing R]
    [StrongRankCondition R] :
    bilinearRank (extraspecialGroupAlgebraMultiplication p m hp hm R) ≤ p ^ (4 * m + 2) := by
  have h := bilinearRank_le_finrank_mul_finrank (extraspecialGroupAlgebraMultiplication p m hp hm R)
  rw
    [finrank_eq_of_basis
      (GroupAlgebras.basis (ExtraspecialGroup p m) R (ExtraspecialGroup.order p m))] at h
  exact h.trans_eq (by ring)

end GroupAlgebras.R006065
